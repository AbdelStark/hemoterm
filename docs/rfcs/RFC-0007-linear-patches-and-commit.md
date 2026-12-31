# RFC-0007: Linear patches, crash-safe commit and undo

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M1 (model), M3 (Blood)

## Summary

An edit exists first as a linear `PendingPatch`, computed in memory. To reach the disk it must become a `LoggedPatch`, which only happens after its inverse is durable in the session log. The commit then replaces the file atomically. After a crash, the file holds either the old or the new bytes, and recovery decides which from digests. `/undo` applies the recorded inverse through the same path.

## Motivation

FR3 requires that cancellation, timeout or denial force a rollback. FR4 requires `/undo` to restore the exact bytes unless something else changed the file. PRD section 6 names a crash in the middle of an edit as a key risk and asks for the inverse patch to be persisted before commit.

## Goals

- No instant at which a crash leaves a partly written file or a change without an undo record.
- Forgetting to resolve a patch is a compile error.
- Undo never overwrites a change made by someone else.

## Non-Goals

- Atomic changes across several files.
- Undoing the effects of `bash` commands.
- Redo.

## Proposed Design

### Types

```blood
namespace hemoterm.tx

@derive(Copy, Eq, Show) pub enum FileState { Absent, Present { sha256: [u8; 32], len: u64 } }
/// `skip` counts unchanged bytes since the end of the previous splice.
pub struct Splice { pub skip: u64, pub old: Vec<u8>, pub new: Vec<u8> }
pub enum Change { Create { bytes: Vec<u8> }, Remove { bytes: Vec<u8> }, Edit { splices: Vec<Splice> } }
pub struct Patch { pub path: RelPath, pub pre: FileState, pub post: FileState, pub change: Change, pub made_dirs: u8 }

pub linear struct PendingPatch { priv patch: Patch }
@derive(Copy, Eq, Show) pub struct Receipt { pub intent: u64, pub post: FileState }

/// Fails if `base` does not match, or if a splice does not match byte for byte.
pub fn apply(p: Patch, base: Option<[u8]>) -> Option<Vec<u8>> fails { PatchError }
pub fn inverse(p: Patch) -> Patch
pub fn stage_write(path: RelPath, base: Option<[u8]>, content: [u8]) -> PendingPatch fails { PatchError }
pub fn stage_edit(path: RelPath, base: [u8], old: [u8], new: [u8], all: bool) -> PendingPatch fails { PatchError }
/// Wraps a complete patch, such as an inverse or an extension's change.
pub fn stage_patch(p: Patch) -> PendingPatch
pub fn PendingPatch.patch(p: PendingPatch) -> view Patch
pub fn PendingPatch.discard(move p: PendingPatch)
```

`stage_write` over an existing file produces one splice after trimming the common prefix and suffix. The largest file is 8 MiB. `inverse` swaps `pre` with `post`, `old` with `new`, and `Create` with `Remove`. Paths follow [RFC-0009](RFC-0009-built-in-tools.md#paths).

### From pending to logged

```blood
namespace hemoterm.session

/// A patch whose intent record is durable. Only `log_intent` creates one.
pub linear struct LoggedPatch { priv patch: hemoterm.tx.Patch, priv intent: u64 }
pub fn log_intent(move p: hemoterm.tx.PendingPatch, call: str, reverts: Option<u64>, t_ms: u64) -> LoggedPatch
    needs { SessionLog } fails { LogError }
pub fn LoggedPatch.intent(p: LoggedPatch) -> u64
/// For `ToolExec` layers only.
pub fn LoggedPatch.release(move p: LoggedPatch) -> hemoterm.tx.Patch
```

`ToolExec.commit` accepts only `LoggedPatch`. The order "undo record first, file second" is therefore checked by the compiler. If logging fails, `log_intent` discards the patch, and the disk is untouched.

### Commit protocol

`ToolExec.commit` releases the patch and calls `tx.commit_file`. That function runs steps 2 to 5 below on the `Store` service, which has a native, an in-memory and a fault-injecting layer:

```blood
namespace hemoterm.tx
pub service Store {
    fn load(path: RelPath, max: u64) -> Option<FileImage> fails { StoreError }
    fn write_temp(path: RelPath, bytes: [u8], mode: Option<u32>) -> TempName fails { StoreError }  // written and synced
    fn publish(temp: TempName, path: RelPath) fails { StoreError }                                 // rename, sync directory
    fn unlink(path: RelPath) fails { StoreError }                                                  // unlink, sync directory
    fn drop_temp(temp: TempName)
    fn missing_parents(path: RelPath) -> u8 fails { StoreError }                                   // how many make_parents would create
    fn make_parents(path: RelPath) -> u8 fails { StoreError }                                      // how many it created
    fn remove_parents(path: RelPath, count: u8)                                                    // the nearest `count`, each only if empty
    fn list_temps() -> Vec<TempName> fails { StoreError }
    fn list_files(skip: Vec<str>, max: u64) -> Vec<str> fails { StoreError }                       // for the picker; max + 1 paths if there are more
}
pub fn commit_file(p: Patch, intent: u64) -> Receipt needs { Store } fails { CommitError }
```

| Step | Action | State after a crash here |
|---|---|---|
| 1 | `log_intent`: append `intent` with patch, sync the log | Before: old bytes, no record. After: old bytes, open intent |
| 2 | `load` and compare with `pre`; stop with `Conflict` if different | Old bytes, open intent |
| 3 | `make_parents` if needed; `write_temp` | Old bytes, open intent, stray temporary file |
| 4 | `load` and compare with `pre` again | Same |
| 5 | `publish`, or `unlink` for `Remove` | New bytes, open intent |
| 6 | The App appends `commit` and syncs | New bytes, closed intent |

The intent is logged before any directory exists, so the number of new directories is counted when the change is staged. For a new file, `ToolExec.stage` asks `missing_parents` and stores the answer in `made_dirs`. If step 3 then creates another number, someone else changed the directories, and the commit stops with `Conflict`. A path that needs more than 255 new directories fails with `Denied`.

After `unlink`, and after a failure that leaves no file at the path, `remove_parents` removes the directories that the change made, as long as they are empty. It ignores directories that are already gone, so it can be repeated.

A failure in steps 2 to 5 drops the temporary file, and the App appends `abort` with the reason. An error from step 5 leaves the result unknown, so the file is loaded once more and the outcome recorded from its digest.

Temporary files are named `.hemoterm-<n>-<session prefix>.tmp` in the target's directory, where `<n>` counts the temporary files of the process. Replacement keeps the permission bits of the old file. A new file gets mode 0644 reduced by the umask; the native layer sets it explicitly, because the standard library's durable write creates files with 0600.

### Recovery

On opening a session, all temporary files with this session's prefix are removed first, because one of them may be in a directory that the change made. Then, for each `intent` without `commit` or `abort`:

| Current file | Action |
|---|---|
| Digest equals `post` | Append `commit` with `recovered: true` |
| Digest equals `pre` | Append `abort` with reason `crash` |
| Anything else | Append `abort` with reason `unknown`; keep the inverse; show a notice naming the file |

If `pre` equals `post`, no patch is staged in the first place. If the file is absent, `remove_parents` runs with the `made_dirs` of the patch before the record is appended, so a crash in between repeats it. Running recovery twice changes nothing further.

### Undo

`/undo` finds the nearest `commit` on the path from the head to the root that has not been reverted. It stages the inverse of its patch and commits it with `reverts` set to that intent. Because the inverse has `pre` equal to the original `post`, step 2 fails with `Conflict` if anything changed the file since, and nothing is written. Repeating `/undo` walks further back. Parent directories created by the original change are removed if they are empty.

An undo is not itself undone by `/undo`; it is skipped along with the change it reverts. A `bash` record between the head and the change does not block undo, but the confirmation line says that command effects are not reverted.

### Theorems

The model proves, for `apply` and `inverse` over byte lists:

- `undo_roundtrip`: if `apply p s = some s'` then `apply (inverse p) s' = some s`.

This is proved already in reduced form, without hashes: `apply` checks old bytes, and digests are an implementation shortcut for the comparison ([RFC-0014](RFC-0014-lean-specification.md)).

### Failure modes

| Failure | Response |
|---|---|
| File changed between read and commit | `Conflict`; tool result tells the model to read again |
| Disk full while writing the temporary file | `abort`; old bytes intact |
| Another process writes between step 4 and step 5 | That write is lost. The window is one system call wide. No portable call compares and renames, so this remains (listed in [06-security](../spec/06-security.md#residual-exposure)) |
| Power loss with a disk that ignores sync | Not covered |

## Alternatives Considered

- **Write in place and restore from the inverse after a crash.** Needs no temporary file. Rejected: other tools would observe partial files.
- **Git as the undo store.** Rejected: many workspaces are not repositories, and creating commits or stashes in the user's repository is intrusive.
- **Store whole old files instead of splices.** Simpler inverse. Rejected: a one-line edit of a large file would store it twice, and the log also serves as the diff shown to the user.
- **Log the intent after the commit.** Saves a sync before the write. Rejected: a crash between the two loses the undo record.
- **A run-time assertion instead of `LoggedPatch`.** Rejected: the type costs three lines and cannot be skipped.

## Drawbacks

- Each edit costs about four syncs, around tens of milliseconds on some disks.
- Editors that hold the old file open keep seeing the old inode.
- Hard links to the file are broken by replacement.
- A patch has no mode. Undoing a removal restores the content with the mode of a new file.

## Migration / Rollout

The Lean model lands in M1. The Blood code lands in M3, first over the in-memory layer.

## Testing Strategy

- Compile refusal: dropped `PendingPatch`; dropped on an error path; committed without logging; forged `LoggedPatch`; forged `PendingPatch`. All five are refused by the pinned compiler in the prototype.
- Exhaustive crash test: for each of 200 random edits, crash the fault-injecting `Store` and `SessionLog` at every operation index. After recovery the file equals the old or new bytes, the log state agrees with it, no temporary file remains, and a second recovery is a no-op.
- The same protocol under `bloodline` schedules ([RFC-0013](RFC-0013-deterministic-replay.md#bloodline-adapter)).
- Random sequences of edit, write, deny, external change and undo against a reference map of file contents.
- Native: kill the process with SIGKILL at random points in 200 runs, then check the same properties.
- A new file in two new directories: undo removes the file and both directories, but keeps a directory that has other content.
- Permission bits 0755 survive an edit; a new file gets 0644 under umask 022.
- `apply` and `inverse` agree with Lean on golden and random patches.

## Open Questions

None.

## References

- FR3, FR4, FR7; PRD section 6, risk 2.
- [RFC-0008](RFC-0008-session-tree-and-log.md), [RFC-0009](RFC-0009-built-in-tools.md).
