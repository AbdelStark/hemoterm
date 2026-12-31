# RFC-0006: Effect boundary and agent loop

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M3 (services), M4 (loop)

## Summary

The agent is a linear state machine, `App`, advanced by one function call per event. It reaches the world through exactly five services: `LlmStream`, `ToolExec`, `SessionLog`, `Approval` and `Render`. No service call waits for the network, a process or the user. Closing the `App` rolls back a pending patch and kills a running command, and the compiler rejects code that forgets to close it.

## Motivation

PRD section 2 names the five effects and FR2 limits the core to them. The same loop must run natively, where the user types while tokens stream, and on wasm32, which has one thread and no fibers. A loop that blocks on the model cannot do both.

## Goals

- One implementation of the loop for native, browser, headless and replay runs.
- Any run is a function of its event sequence and service replies.
- Every tool call recorded in a session has exactly one result.

## Non-Goals

- Parallel tool calls, background agents, automatic context compaction.
- Resuming a half-finished model reply after a restart.

## Proposed Design

### Services

```blood
namespace hemoterm.agent

pub service LlmStream {
    fn open(request: ModelRequest) -> u64 fails { LlmError }
    /// Returns the next event, or `Pending`. Never waits.
    fn poll(stream: u64) -> StreamEvent
    /// Ends a stream. Does nothing if it has ended.
    fn cancel(stream: u64)
}

pub service ToolExec {
    fn read(args: ReadArgs) -> ToolText fails { ToolError }
    fn list_files() -> FileList fails { ToolError }
    /// Computes a change. Writes nothing. `known` is the state of the file that the model saw last.
    fn stage(change: ChangeArgs, known: Option<hemoterm.tx.FileState>) -> hemoterm.tx.PendingPatch fails { ToolError }
    /// The lines that a change removes and adds, with context. For display.
    fn preview(patch: hemoterm.tx.Patch) -> Vec<hemoterm.tui.DiffLine> fails { ToolError }
    /// Applies a logged patch. Consumes it on success and on failure.
    fn commit(move p: hemoterm.session.LoggedPatch) -> hemoterm.tx.Receipt fails { hemoterm.tx.CommitError }
    fn spawn(args: BashArgs) -> hemoterm.tx.ChildHandle fails { ToolError }
    fn poll_child(h: hemoterm.tx.ChildHandle, mut out: Vec<u8>) -> hemoterm.tx.ChildPoll
    /// Asks the child's process group to end. Returns at once.
    fn stop_child(h: hemoterm.tx.ChildHandle)
    fn reap(move h: hemoterm.tx.ChildHandle, how: hemoterm.tx.Reap) -> hemoterm.tx.ChildExit
    fn ext_tools() -> Vec<ToolSpec>
    /// Runs an extension tool to completion and returns its text and staged changes.
    fn ext_call(tool: str, args_json: str) -> ExtReply fails { ToolError }
    fn ext_admin(op: hemoterm.tui.ExtOp) -> str fails { ToolError }
}

pub service Approval { fn decide(request: ApprovalRequest) -> Verdict }
pub service Render {
    fn present(bytes: [u8])
    /// Whether everything that was presented is sent. Never waits.
    fn ready() -> bool
}
```

`SessionLog` is declared in `hemoterm.session` ([RFC-0008](RFC-0008-session-tree-and-log.md#service)), because `LoggedPatch` depends on it. `Verdict` is defined in [RFC-0010](RFC-0010-approval-policy.md).

A frame is a difference to the frame before it, so none can be dropped. The App draws no new frame until `ready`. A terminal that reads slowly gets fewer frames, and what waits for it stays below one frame.

A patch has only the bytes that change, not the lines around them. `preview` reads the file and gives the lines for the approval panel and the tool card.

No signature carries time, randomness or a file descriptor. Lower-level services such as `Store`, `Proc` and `CheckpointSigner` exist below these five. They appear in the `needs` of layers, never in the `needs` of `App`.

### Events and the step function

```blood
pub enum Event { Input { input: hemoterm.tui.Input }, Resize { size: hemoterm.tui.Size }, Tick, Quit }

pub linear struct App { .. }

/// `log` is the content that `history` was loaded from. The tree has only offsets, and undo and requests need the records.
pub fn App.open(config: AppConfig, move history: hemoterm.session.Tree, move log: Vec<u8>) -> App
pub fn App.step(mut a: App, now_ms: u64, event: Event) -> Wake
    needs { LlmStream, ToolExec, hemoterm.session.SessionLog, Approval, Render }
/// Discards a pending patch, kills a running child, cancels the stream, records interruptions.
pub fn App.close(move a: App) needs { LlmStream, ToolExec, hemoterm.session.SessionLog }

/// When the host must call `step` again even without input.
@derive(Copy, Eq, Show) pub enum Wake { OnInput, Within { ms: u32 }, Exit { code: u8 } }
```

`now_ms` is supplied by the host and never decreases. `step` performs a bounded amount of work: at most 64 stream events or 64 KiB of child output, one tool action, and at most one frame.

### Phases

| Phase | Holds | Leaves when |
|---|---|---|
| `Idle` | nothing | The user submits a prompt or runs a command |
| `Streaming` | stream id | `Done`, `Failed`, or interrupt |
| `Deciding` | `PendingPatch` or a command to run | Verdict or key press |
| `Running` | `ChildHandle` | Exit, or 2 seconds after a timeout or interrupt |
| `Backoff` | retry deadline | Deadline or interrupt |

A turn is: append the user record; open a stream; on `Done`, append the assistant record; if the stop reason is `ToolUse`, execute its tool calls in order, append one result each, and open the next stream; otherwise return to `Idle`. Tool calls of a reply that stopped for another reason are not executed ([RFC-0011](RFC-0011-model-providers.md#wire-formats)). A turn stops after `max_rounds` model replies, by default 50, with a notice.

### Invariants

| ID | Invariant |
|---|---|
| INV-PAIR | Every `tool_call` record has exactly one `tool_result` record before the next model request. An interrupted call gets the result `interrupted` |
| INV-HOLD | A `PendingPatch` or `ChildHandle` exists only inside `App`, and only in `Deciding` or `Running` |
| INV-FIVE | The `needs` row of every function in `agent` is a subset of the five services |
| INV-BOUND | Event queues are bounded; when a stream outpaces the loop, its reader waits |

The head can move to a node between the calls of a reply. The next message then first records `interrupted` for each call that has no result on the new path.

### Interrupt

Esc cancels the stream, discards a pending patch, records results for the current and remaining calls, and returns to `Idle` within one step. If a child is running, the App first calls `stop_child`, keeps polling, and calls `reap(Kill)` when the child has exited or after 2 seconds. `App.close` calls `reap(Kill)` at once. It draws nothing, because the host restores the terminal. Partial assistant text is kept and marked `interrupted`.

### System prompt

The request starts with a fixed text that describes the four tools and the workspace path, followed by the optional `system_append` string of the user's configuration. The text is versioned as `prompt/1` and recorded in the session root. It contains no date or other changing value, because requests are append-only ([RFC-0011](RFC-0011-model-providers.md#append-only-requests)).

### Failure modes

| Failure | Response |
|---|---|
| Tool fails | The error text becomes the tool result, flagged as an error; the turn continues |
| Unknown tool name or malformed arguments | Same, without asking for approval |
| Model fails before the first event | Retry policy of [RFC-0011](RFC-0011-model-providers.md#retries) |
| Model fails mid-reply | Partial text is kept as `interrupted`; the turn ends |
| `SessionLog.append` fails | The turn stops, nothing further is executed, the status bar shows the error, and the App becomes read-only |
| Context limit exceeded | The provider error is shown with the advice to `/fork` from an earlier node |

## Alternatives Considered

- **A blocking loop on fibers.** Reads naturally. Rejected: natively, deterministic forks run inline, and wasm32 has no fibers.
- **A pure function that returns a list of commands.** Easy to test. Rejected: linear values would have to travel through data that an interpreter might drop, and FR2 asks for effects in signatures.
- **A thread for the agent and one for the interface.** Rejected: shared state needs locks, and the order of events would depend on the scheduler.
- **More services in `App`'s row, such as `Clock`.** Rejected: FR2 lists five. Passing `now_ms` is simpler and replayable.

## Drawbacks

- The loop is written as an explicit state machine.
- `ToolExec` has twelve operations, which is wide for one service.
- An extension call blocks the loop until it ends or runs out of fuel ([RFC-0012](RFC-0012-sandboxed-extensions.md#drawbacks)).

## Migration / Rollout

Services and `App.close` land in M3 with scripted layers. The full loop lands in M4.

## Testing Strategy

- The prototype in [evidence](../spec/evidence/README.md) already checks that linear values cross service boundaries and that `App` may hold them.
- Compile refusal: dropping an `App`; calling `Render.present` without `needs`; committing an unlogged patch.
- Property: random event sequences, including interrupts at every step, keep INV-PAIR and leave no live child or patch, counted by the test layers.
- Step bound: a stream that is always ready cannot delay a queued key event beyond one step.
- A turn with 51 tool rounds stops at 50.

## Open Questions

None.

## References

- PRD section 2 (effect boundary), FR2, FR3.
