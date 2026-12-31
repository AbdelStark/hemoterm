# RFC-0009: Built-in tools and workspace policy

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M3 (edits, child handle), M4 (tools)

## Summary

There are four built-in tools: `read`, `write`, `edit` and `bash`. File tools accept workspace-relative paths only, and refuse to change a file the agent has not seen in its current form. `bash` runs in its own process group under a linear handle, with a timeout, bounded output and an environment without provider keys. It is not sandboxed, and this RFC says so wherever it matters.

## Motivation

PRD section 2 fixes the four tools and asks for "workspace-scoped policies" and "conflict rejection". FR3 asks for linear process handles. Models produce wrong paths, stale edits and commands that never end; each needs a defined result.

## Goals

- A file tool cannot name anything outside the workspace.
- An edit based on stale content is rejected before anything is written.
- No child process outlives its handle.

## Non-Goals

- Confining what `bash` can do. Approval is the control ([RFC-0010](RFC-0010-approval-policy.md)).
- Interactive commands, terminal programs, background jobs.
- Search, listing or web tools. `bash` and extensions cover them.

## Proposed Design

### The layer

`agent.Tools` is the only `ToolExec` layer. It needs the services `tx.Store`, `tx.Proc` and `agent.ExtHost` ([RFC-0012](RFC-0012-sandboxed-extensions.md#host-interface)) and holds no state. Native, browser and test runs differ only in the layers beneath it, so tool behaviour is written and tested once.

### Schemas

| Tool | Arguments | Result |
|---|---|---|
| `read` | `path`; `offset` (first line, from 1); `limit` (lines, default 2,000) | The file text; if something was omitted, then a line that says what |
| `write` | `path`; `content` | Path, bytes, lines added and removed |
| `edit` | `path`; `old`; `new`; `all` (default false) | Same |
| `bash` | `command`; `timeout_ms` (default 120,000, at most 600,000) | Combined output, exit status, duration |

Unknown or missing arguments are errors. Results are at most 256 KiB for `read`, plus the last line, and 64 KiB for `bash`. `read` stops between lines, or between characters if the first line alone is longer; for `bash`, the first and last 32 KiB are kept with a line giving the number of bytes dropped.

### Paths

```blood
namespace hemoterm.tx
/// UTF-8, relative, `/`-separated, 1 to 4,096 bytes. No empty, `.` or `..` component, NUL, control byte or backslash.
pub struct RelPath { priv text: str }
pub fn RelPath.parse(text: str) -> RelPath fails { PathError }
```

An absolute path inside the workspace root is accepted and made relative. Any other absolute path is `Outside`.

The native `Store` resolves the parent directory and requires the result to be inside the resolved root. `read` follows symbolic links only if the target is also inside. A change refuses a path with a symbolic link in any component: replacement would destroy a link at the end, and a link on the way would make the changed file another one than the approved path names. For the same reason it refuses a path that the disk spells differently, which a file system that ignores case would otherwise accept. Paths under `.git/` can be read but not changed.

This is a guard against mistakes, not a security boundary: another process could swap a directory between the check and the use, and `bash` has no such limits.

### Knowing the file

The App keeps, per path, the digest last shown to or written by the agent, and passes it to `stage`. `agent.Tools` compares it with the file.

| Request | File exists, digest known and equal | Known, differs | Never seen |
|---|---|---|---|
| `edit` | Proceed | `Stale` | Proceed; the exact match is evidence enough |
| `write` | Proceed | `Stale` | `Unread` |

A `write` to a path that does not exist always proceeds. The table is rebuilt from the active path of the session log on load and whenever the head moves, so it has nothing from another branch. The result of a `read` that omits nothing is exactly the file, and gives its digest. A file of which only a part was shown is unknown after that, because the log does not have the digest of the whole.

An undo or a change by an extension is not shown to the agent. It leaves the table as it is, so the next change of that file is `Stale`.

### Edit matching

`old` must be non-empty valid UTF-8 and is compared byte for byte. With `all` false it must occur exactly once. Overlapping occurrences count separately for the uniqueness check; replacement with `all` proceeds left to right without overlap.

| Condition | Error |
|---|---|
| No occurrence | `NoMatch`; if a match exists after ignoring trailing whitespace or CRLF, the message says so |
| More than one | `Ambiguous { count }` |
| `old` equals `new` | `NoChange` |
| File is not UTF-8 or contains NUL | `Binary` |

There is no fuzzy application. The hint tells the model what to fix.

### Commands

```blood
namespace hemoterm.tx
/// A running command. Exactly one `reap` ends it.
pub linear struct ChildHandle { priv id: u64 }
@derive(Copy, Eq, Show) pub enum ChildPoll { Pending, Output { bytes: u64 }, Exited }
@derive(Copy, Eq, Show) pub enum Reap { Collect, Kill }
@derive(Copy, Eq, Show) pub enum ChildExit { Code { n: u8 }, Signal { n: u8 }, Killed }

/// Below `ToolExec`. Native, scripted and refusing layers exist.
pub service Proc {
    fn spawn(command: str) -> ChildHandle fails { ProcError }
    fn poll(h: ChildHandle, mut out: Vec<u8>) -> ChildPoll
    fn stop(h: ChildHandle)
    fn reap(move h: ChildHandle, how: Reap) -> ChildExit
}
/// For `Proc` layers only.
pub fn ChildHandle.adopt(id: u64) -> ChildHandle
pub fn ChildHandle.retire(move h: ChildHandle) -> u64
```

The native layer runs `bash --noprofile --norc -c <command>` in the workspace root with `std.sys.spawn_io`. Standard input is closed. Standard error is merged into standard output. The child leads its own process group.

`stop` sends SIGTERM to the group and returns. `reap(Kill)` calls `IoChild.abort`, which kills the group with SIGKILL and reaps the child. `reap(Collect)` is valid after `Exited`, and also kills what remains of the group, so background jobs end with the command. The agent checks the timeout against `now_ms`; on timeout or interrupt it calls `stop`, polls for up to 2 seconds, and then calls `reap(Kill)` ([RFC-0006](RFC-0006-effect-boundary-and-agent-loop.md#interrupt)). The tool result says whether the command timed out.

A process that starts its own session escapes the group. This is documented, not prevented.

The child's environment is the parent's without variables named in any provider's `key_env`, and without names matching `*_API_KEY`, `*_TOKEN` or `*_SECRET` unless listed in `bash.env_allow`. `TERM=dumb`, `NO_COLOR=1`, `PAGER=cat` and `GIT_TERMINAL_PROMPT=0` are set.

### File listing

`list_files` walks the workspace for the `@` picker, at most 50,000 entries, skipping directories named in `ignore_dirs` (default `.git`, `node_modules`, `target`, `dist`, `.venv`, `.lake`) and symbolic links to directories. Order is by path bytes. It is not offered to the model. `Tools` gets `ignore_dirs` and asks `Store.list_files` ([RFC-0007](RFC-0007-linear-patches-and-commit.md)). The list has only what `read` could open: a link to a file inside the root is listed, and a name that is not UTF-8 or not a valid `RelPath` is not. A directory that cannot be read is left out. With more than 50,000 files, the first ones in this order are listed.

### Failure modes

| Failure | Response |
|---|---|
| `bash` is not installed | `spawn` fails with `NoShell`; the tool result says so |
| Output flood | Bytes beyond the kept ranges are counted and dropped; reading continues so the child does not block |
| Child ignores SIGTERM | Killed after 2 seconds |
| hemoterm is killed with SIGKILL | The child's pipes close; a child that ignores this survives |

## Alternatives Considered

- **Run commands in a pseudo-terminal.** Programs then behave as for a person, and the PRD speaks of PTY transactions. Rejected: the available package needs C bindings, output fills with control sequences, and programs start to prompt. The linear handle is the same either way.
- **Fuzzy edit matching.** Raises the success rate of weak models. Rejected: the PRD specifies exact match, and a wrong guess changes the wrong code.
- **A persistent shell.** Keeps `cd` and variables. Rejected: state between calls is invisible in the log and breaks replay.
- **An operating system sandbox for `bash`.** Worth having. Rejected for v0.1: it differs per platform, and the PRD puts isolation in extensions.

## Drawbacks

- `write` needs a prior `read` for existing files, which costs a round trip.
- The ignore list is not `.gitignore`.

## Migration / Rollout

`tx` types and the in-memory layers land in M3; the native layers and schemas in M4.

## Testing Strategy

- Path table of at least 50 cases: `..`, absolute inside and outside, control bytes, links inside, outside and dangling, `.git/config`.
- Edit table: zero, one, two and overlapping occurrences; CRLF files; NUL; empty `old`; missing final newline.
- The knowledge table, all six cells, and after reload.
- A command that spawns a background grandchild: no process of the group is alive after `reap`, for exit, timeout and interrupt.
- `yes` with a 1-second timeout: memory stays bounded and the counted bytes are consistent.
- Environment: a provider key set in the parent is absent in the child.
- Compile refusal: dropped `ChildHandle`; reaped twice.

## Open Questions

None.

## References

- PRD section 2; FR3, FR4; M4.
