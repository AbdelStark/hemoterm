# 05 Observability

hemoterm sends no telemetry. Everything described here stays on the user's machine or in CI artifacts.

## Sources

| Source | Purpose | Contents |
|---|---|---|
| Session log | What happened | Complete: prompts, replies, tool calls, patches |
| Trace, `--record` | Reproduce a run | Complete, plus event times |
| Diagnostic log | Why the program behaved so | Codes, sizes, durations; no contents |
| Status bar | Live state | Model, tokens, branch, mode, extension fuel |
| `run --json` | Automation | Session content as events |

## Diagnostic log

`HEMOTERM_LOG=FILE` turns it on. It is off by default and never goes to the terminal, where it would corrupt frames. Format: JSON Lines, schema `hemoterm.diag/1`:

```json
{"t":1532,"level":"info","event":"commit","intent":41,"bytes_old":812,"bytes_new":820,"ms":6}
```

| Event | Fields |
|---|---|
| `start`, `exit` | version, target, exit code |
| `stream_open`, `stream_end` | provider, model, status, stop, events, bytes, ms, retry |
| `tool` | tool, outcome code, ms, result bytes |
| `approval` | tool, approved, source |
| `commit`, `abort`, `recover` | intent, sizes, reason, ms |
| `child` | exit, output bytes, dropped bytes, ms |
| `ext_load`, `ext_call` | name, digests, fuel used, outcome |
| `frame` (level `debug`) | bytes, cells, draw and diff time |
| `log_error` | code |

Levels are `error`, `warn`, `info`, `debug`; `HEMOTERM_LOG_LEVEL` selects one, by default `info`. Events are produced in `host` layers, which have a clock and files. The core does not log. What it does is visible at its service calls, and `host` wraps those.

## Counters

At exit with `debug`, one `summary` event gives: frames, frame bytes, median and p95 frame time, steps, longest step, model tokens, retries, commits, aborts, children, extension calls and fuel. The same counters exist in test layers, which use them to check that no patch or child is left (INV-HOLD).

## Redaction

| Data | Session log | Trace | Diagnostic log | Error messages |
|---|---|---|---|---|
| Provider keys | Never | Never | Never | Never |
| Values of `ext_secrets` | Never | Never | Never | Never |
| Prompts, replies, file contents, command output | Yes | Yes | Never | Never |
| Commands | Yes | Yes | Never | Never |
| Workspace paths | Yes | Yes | Never | Yes |

Keys and secret values are held in a type without `Show`, so that formatting one does not compile. As a second barrier, `host` replaces their exact values with `[key]` in provider error texts. If a command prints a secret that hemoterm does not know, it will be in the session log. The documentation says so.

## Diagnosing a problem

1. `hemoterm session verify` checks the log.
2. `hemoterm replay TRACE --check` shows whether the current build behaves as recorded.
3. A bug report should contain the version, the diagnostic log and, if possible, a scenario. The issue template asks people not to attach session logs or traces from private work.
