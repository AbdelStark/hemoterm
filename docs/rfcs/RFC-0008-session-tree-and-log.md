# RFC-0008: Session tree and log format

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M1 (model), M3 (Blood)

## Summary

A session is an append-only JSON Lines file. Each record has a dense integer id, a parent with a smaller id, and a hash that chains it to the previous line. Branches are paths from a node to the root; `/fork` and `/tree` move a head pointer by appending a record. An optional signer signs the chain hash.

## Motivation

PRD section 2 asks for an append-only tree that supports `/tree` and `/fork` without mutating earlier branches, serialized as JSONL, with optional signing through `sanguine`. FR4 forbids overwriting history.

## Goals

- No operation changes or removes a complete line.
- The log alone restores the conversation, the branch structure and the undo state.
- The same run writes the same bytes on every target.

## Non-Goals

- Synchronizing sessions between machines, encryption at rest, searching across sessions.

## Proposed Design

### Service

```blood
namespace hemoterm.session

pub service SessionLog {
    /// Appends one record below the head and returns its id. `record.parent` is ignored.
    /// `Sync` returns after the bytes are durable.
    fn append(record: Record, durability: Durability) -> u64 fails { LogError }
}
@derive(Copy, Eq, Show) pub enum Durability { Buffered, Sync }

pub struct Record { pub parent: Option<u64>, pub t_ms: u64, pub body: Body }
pub struct Tree { priv nodes: Vec<NodeMeta>, priv head: Option<u64>, priv branches: Vec<BranchName> }

pub fn load(bytes: [u8]) -> Loaded fails { LoadError }
pub fn Tree.path(t: Tree, node: u64) -> Vec<u64>          // nearest first
pub fn Tree.children(t: Tree, node: u64) -> Vec<u64>
pub fn Tree.undo_target(t: Tree) -> Option<u64>
```

### Line format, `hemoterm.session/1`

```json
{"id":3,"parent":2,"t":1767052800000,"kind":"tool_call","body":{"call":"c1","tool":"edit","args":{}},"chain":"<64 hex>"}
```

Keys appear in this order with no spaces. Integers only; strings use the shortest JSON escapes. `chain` is SHA-256 over the previous line's chain value (32 bytes, zeros for the first line) followed by the bytes of this line up to and including the comma before `"chain"`. `t` is milliseconds from the event that caused the record.

| Kind | Node | Body |
|---|---|---|
| `session` | yes, id 0 | schema, workspace path, prompt version, build id |
| `user` | yes | text |
| `assistant` | yes | parts (text, opaque provider parts, tool calls), model, usage, stop reason, `epoch`, `interrupted` |
| `tool_call` | yes | call id, tool, arguments |
| `approval` | yes | call id, verdict, source (`user`, `auto`, `policy:<rule>`) |
| `intent` | yes | call id, patch, `reverts` |
| `commit`, `abort` | yes | intent id, state or reason, `recovered` |
| `tool_result` | yes | call id, text, error flag, truncated byte count |
| `head` | no | target node |
| `fork` | no | target node, branch name |
| `ext` | no | extension name, action, manifest digest, module digest |
| `checkpoint` | no | chain value, scheme, public key digest, signature |

*Nodes* can be the head and appear on paths. The others are control records, whose parent is the head at the time. Patches store bytes as base64.

### Head and branches

Appending a node makes it the head. A `head` or `fork` record sets the head to its target. The next node then has that target as parent, which creates a branch. Branches are named `main`, then `b1`, `b2` and so on, or by the user. The status bar shows the branch of the head.

Moving the head changes the conversation, not the files. The workspace has one history, shared by all branches. When the head moves away from applied changes, a notice says how many changes stay on disk. A change that was undone on the way does not count, and an undo of a change that stays on the path does. `/undo` considers only the active path, and digests prevent it from damaging another branch's work ([RFC-0007](RFC-0007-linear-patches-and-commit.md#undo)).

### Invariants

| ID | Invariant |
|---|---|
| INV-APPEND | The bytes of a complete line never change |
| INV-PARENT | `parent < id` for every record but the first |
| INV-CHAIN | Each `chain` verifies against the previous line |
| INV-PATH | Appending any record leaves the path of every existing node unchanged |

INV-PATH is theorem `append_chain` in the Lean model.

### Files

Sessions live in `$XDG_STATE_HOME/hemoterm/sessions/<workspace digest>/<session id>.jsonl`, by default under `~/.local/state`. Directories have mode 0700 and files 0600, because logs contain source code and command output. The session id is the start time in UTC and 8 random hex digits. An exclusive lock on the file prevents two processes from writing the same session.

`user`, `intent`, `commit`, `abort`, `head`, `fork` and `checkpoint` are written with `Sync`. The rest are buffered and become durable with the next sync or on exit.

### Loading

| Condition | Response |
|---|---|
| The last line is incomplete or does not parse | Its bytes are copied to `<file>.torn` and the file is truncated to the last good line |
| A chain mismatch or invalid line anywhere else | The session opens read-only and names the line |
| Unknown `kind` or schema | Read-only |
| A `tool_call` without a result | A `tool_result` marked `interrupted` is appended |
| An open `intent` | Recovery of [RFC-0007](RFC-0007-linear-patches-and-commit.md#recovery) |

### Checkpoint signing

```blood
pub service CheckpointSigner { fn sign(chain: [u8; 32]) -> Option<Signed> fails { SignError } }
pub struct Signed { pub scheme: str, pub key_sha256: [u8; 32], pub signature: Vec<u8> }
```

The log layer calls it when a session closes cleanly. `CheckpointSigner.None` is the default and returns `None`. The `sign/` package implements it with `sanguine`'s ML-DSA profile through `seal_deterministic`, with the context string `hemoterm.checkpoint/1`. `hemoterm session verify FILE --key FILE` checks the chain and the signatures. A signature covers every line above it.

The chain by itself detects accidental damage only. Anyone who can write the file can recompute it.

### Failure modes

| Failure | Response |
|---|---|
| Disk full on append | `LogError`; the App becomes read-only and no tool runs afterwards |
| Lock held | Exit code 1, naming the session; `--session` with another id works |
| Signing fails | A warning; the session closes unsigned |

## Alternatives Considered

- **SQLite.** Good at queries and crash safety. Rejected: it is C code, and the PRD specifies JSONL.
- **One file per branch.** Rejected: forking copies history, and shared ancestors diverge.
- **Random ids.** Merge well across machines. Rejected: dense ids make INV-PARENT checkable at sight and replay byte-identical.
- **A Merkle tree over branches.** Allows signing one branch. Rejected for v0.1: a chain over the file covers every branch at once.
- **Restore files when the head moves.** Attractive, but one confirmation could rewrite many files, and `bash` effects would make the result wrong. Not in the PRD.

## Drawbacks

- Logs grow without limit and store file contents in clear text.
- Moving between branches can leave the model's context out of step with the files. The notice is the only mitigation.

## Migration / Rollout

Readers accept only versions they know. A new version ships with a converter in `hemoterm session`.

## Testing Strategy

- Lean: append and fork preserve paths; loading golden logs gives the same tree in Lean and Blood.
- Property: random append, fork and head sequences keep all four invariants and keep earlier file bytes as a prefix.
- Truncate a log at every byte offset; loading always succeeds and yields a prefix of the records.
- Flip one byte in each line; loading reports that line.
- The serializer is canonical: parsing and writing a golden file gives equal bytes on native and wasm32.
- Checkpoint verification fails after any earlier line changes.

## Open Questions

- **OPEN QUESTION OQ-3 (owner: AbdelStark, resolve in the M3 signing issue):** which `sanguine` release first exposes `seal_deterministic` for ML-DSA? Until then `sign/` stays out of the workspace.

## References

- PRD section 2, FR4, FR7, M3.
