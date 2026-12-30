# RFC-0016: Command line and native host

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M2 (terminal), M4 (commands)

## Summary

`hemoterm` opens the interactive interface; `hemoterm run` works without a terminal and prints JSON events; `hemoterm replay` and `hemoterm session` inspect recorded work. The host layer owns the terminal, turns input and time into `App.step` calls, and restores the terminal on every way out, including a crash of the program.

## Motivation

PRD section 4 asks `cli` for a native PTY runner, a headless JSON mode and `--seed`. FR6 keeps the terminal code out of the core.

## Goals

- The terminal is usable after exit, interrupt, kill by SIGTERM, and a trap.
- Scripts can tell results apart by exit code and parse one stable event format.

## Non-Goals

- A server mode, shell completion, Windows support, project-level configuration files.

## Proposed Design

### Commands

```
hemoterm [DIR] [--model NAME] [--approve ask|edits|all|deny|policy] [--policy FILE]
         [--session ID | --continue] [--ext DIR]... [--ext-fuel N] [--record FILE]
         [--scenario FILE [--seed N]]
hemoterm run -p TEXT|- [--json] [same options as above]
hemoterm replay FILE [--check] [--seed N] [--json]
hemoterm session list | show ID | verify FILE [--key FILE]
hemoterm --version
```

`DIR` is the workspace root and defaults to the current directory. `--approve policy` requires `--policy`. `--seed` is a decimal `u64`; with `--scenario` it selects the run of [RFC-0013](RFC-0013-deterministic-replay.md), and without it, it only fixes retry jitter. `replay` accepts a trace or a scenario.

### Exit codes

| Code | Meaning |
|---|---|
| 0 | Finished |
| 1 | Host error: file, lock, terminal |
| 2 | Usage, configuration or policy error |
| 3 | `run`: the model provider failed |
| 4 | `run`: the turn ended early (denials, round limit, refusal) |
| 5 | `session verify`: chain or signature invalid |
| 6 | `replay --check`: diverged |
| 101 | Internal defect: a Blood trap |
| 128 + n | Ended by signal n |

### Headless events, `hemoterm.events/1`

One JSON object per line on standard output, each with `type` and `t`: `start` (session id, model, schema), `text`, `tool_call`, `approval`, `tool_result`, `usage`, `error`, `end` (reason, session id). Texts are the same as in the session log. Without `--json`, `run` prints the final assistant text only. Diagnostics go to standard error.

### Configuration

`$XDG_CONFIG_HOME/hemoterm/config.json`, schema `hemoterm.config/1`, with `providers`, `default_model`, `approve`, `policy`, `max_rounds`, `system_append`, `bash.env_allow`, `ignore_dirs`, `ext_secrets` and `signing_key`. Command-line options override it. Unknown fields are errors. No file inside the workspace is read as configuration, because a cloned repository is untrusted.

### Main loop

```blood
namespace hemoterm.host
pub fn run_interactive(move app: hemoterm.agent.App, tty: Terminal) -> u8
```

The loop waits on standard input, a waker and a deadline with `std.sys.Poll`. The deadline comes from the last `Wake`. Stream and child reader tasks call the waker when data arrives. After a wakeup, the loop reads available input, decodes it, and calls `App.step` once per input and once with `Tick`. `now_ms` is monotonic time since start plus the wall clock at start.

SIGWINCH causes a size query and `Event.Resize`. SIGINT cannot come from the keyboard in raw mode; SIGINT from elsewhere, SIGTERM and SIGHUP cause `Event.Quit`.

### Terminal setup

On entry: raw mode with `std.sys.Tty.raw_mode`; `CSI ? 1049 h` (alternate screen); `CSI ? 7 l` (no autowrap); `CSI ? 2004 h` (bracketed paste); `CSI ? 2026 $ p`, a query for synchronized output. If the reply says the mode is supported and arrives within 100 ms, `caps.sync` is true. A later reply is ignored.

On exit, in reverse: end synchronized output, `CSI m`, `CSI ? 2004 l`, `CSI ? 7 h`, `CSI ? 25 h`, `CSI ? 1049 l`, then `Tty.restore`.

Blood traps skip `defer`, so ordinary cleanup is not enough. Before entering raw mode, the host registers the exit bytes with the standard library's `std.os.ExitCleanup` service. The runtime then writes them and restores the mode on a trap or a fatal signal. This was checked on macOS with the pinned compiler: after a bounds trap (exit code 101), SIGTERM, SIGHUP and SIGINT, the bytes were written and the terminal mode was restored. The service requires `host/` to declare the `ffi` symbol `getpid`. SIGKILL cannot be handled; the documentation mentions `reset`.

If standard input or output is not a terminal, the interactive command exits with 1 and suggests `run`.

### Native layers

| Service | Layer | Uses |
|---|---|---|
| `Render` | `host.TtyRender` | One write per frame, retried until complete |
| `Store` | `host.DirStore` | `std.sys.Fs` |
| `Proc` | `host.Shell` | `std.sys.spawn_io` |
| `SessionLog` | `host.FileLog` | `std.sys.Fs`, file lock |
| `LlmStream` | `host.Http` | `http.HttpStream`, tasks |
| `Approval` | five layers of RFC-0010 | none |

### Failure modes

| Failure | Response |
|---|---|
| Terminal disappears | Write fails; `App.close`; exit 1 |
| Slow terminal | Frames are not queued. While a write is pending, steps continue and the next frame is computed from the latest state |
| Trap | Terminal restored by the hook, message on standard error, exit 101; recovery at the next start |

## Alternatives Considered

- **Inline output without the alternate screen.** Discussed in [RFC-0004](RFC-0004-transcript-layout-and-widgets.md#alternatives-considered).
- **A supervising parent process that restores the terminal.** Handles even SIGKILL. Rejected: a second process for a rare case, when the runtime hook covers traps and signals. It remains the fallback if a compiler upgrade removes `ExitCleanup`.
- **TOML configuration.** Friendlier to edit. Rejected: the standard library reads JSON, and the browser and tests share the parser.
- **Reading instructions or settings from the workspace.** Convenient for teams. Rejected for v0.1: not in the PRD, and it lets a repository influence approval.

## Drawbacks

- JSON configuration has no comments.
- Users must repeat a policy path or put it in their own configuration.

## Migration / Rollout

The terminal session and a demo view land in M2, `session` in M3, the rest in M4.

## Testing Strategy

- A test driver opens a pseudo-terminal with Python's standard `pty` module and checks the restored mode and the exit bytes after: `/quit`, double Ctrl+C, SIGTERM, a forced trap, and a provider error. This tool is for tests only and is not linked.
- Golden JSON events for three scenarios, and validation against a schema.
- One test per exit code.
- Standard input that is not a terminal.
- A repository containing a `config.json` and a policy file has no effect.
- A terminal reader that stalls for 2 seconds: memory stays bounded and the last frame is correct.

## Open Questions

None.

## References

- PRD section 4 (`cli`), FR6.
