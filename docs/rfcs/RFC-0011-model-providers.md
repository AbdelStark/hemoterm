# RFC-0011: Model providers

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M4

## Summary

Three layers implement `LlmStream`: `Http` for remote providers, `Local` for `bloodtorch`, and `LlmReplay` for scripted runs. All produce the same normalized events. `Http` speaks two wire formats, named `messages` and `chat`, selected per provider in the configuration. Keys come from environment variables and never reach a log, a child process or the model.

## Motivation

PRD section 2 asks for "remote HTTP streaming providers, a local bloodtorch model backend, and deterministic script replay". M4 requires both `LlmReplay` and live adapters to work end to end.

## Goals

- The agent loop contains no provider-specific code.
- Any split of the same response bytes gives the same events.
- CI needs no network and no key.

## Non-Goals

- Provider-side tools, images, prompt caching controls, OAuth, cost accounting.
- A list of known models. The user names them.

## Proposed Design

### Normalized types

```blood
namespace hemoterm.agent

pub struct ModelRequest { pub model: ModelRef, pub system: str, pub messages: Vec<Message>, pub tools: Vec<ToolSpec>, pub max_output: u32 }
pub enum Part {
    Text { text: str }
    ToolCall { id: str, name: str, args_json: str }
    ToolResult { id: str, text: str, is_error: bool }
    /// Provider data that must be returned unchanged, such as signed reasoning.
    Opaque { wire: str, json: str }
}
pub struct Message { pub role: Role, pub parts: Vec<Part> }

pub enum StreamEvent {
    Pending
    Text { delta: str }
    ToolStart { id: str, name: str }
    ToolArgs { delta: str }
    PartEnd
    Opaque { json: str }
    Usage { input: u64, output: u64 }
    Done { stop: StopReason }
    Failed { error: LlmError, retry_after_ms: Option<u32> }
}
@derive(Copy, Eq, Show) pub enum StopReason { EndTurn, ToolUse, MaxTokens, ContextFull, Refused, Other }
@derive(Copy, Eq, Show) pub enum LlmError { Config, Auth, RateLimited, Overloaded, BadRequest, ContextTooLong, Transport, Protocol, Timeout, Cancelled }
```

Event order: any number of parts, each `Text*`, or `ToolStart ToolArgs* PartEnd`, or `Opaque`; `Usage` at any point; then exactly one `Done` or `Failed`. Tool arguments are parsed only after `PartEnd`. Reasoning text is not shown. When a provider requires it back, it travels as `Opaque` and is stored in the session. Opaque parts are sent only to the wire format that produced them.

### Configuration

```json
{"providers":[{"name":"main","wire":"messages","base_url":"https://api.example.com","key_env":"MAIN_API_KEY",
  "models":[{"id":"model-a","context_tokens":200000,"max_output_tokens":16000}]}],
 "default_model":"main/model-a"}
```

### Wire formats

| | `messages` | `chat` |
|---|---|---|
| Request | `POST {base_url}/v1/messages` | `POST {base_url}/chat/completions` |
| Key header | `x-api-key`, plus `anthropic-version: 2023-06-01` | `authorization: Bearer` |
| Stream | Server-sent events with typed content blocks | Server-sent events with choice deltas, ended by `[DONE]` |
| Tool arguments | `input_json_delta` | `tool_calls[i].function.arguments` |
| Unknown event types | Ignored | Ignored fields |
| Unknown stop reason | `Other` | `Other` |

The parsers are pure functions in `agent`, `fn WireParser.feed(mut p: WireParser, bytes: [u8], mut out: Vec<StreamEvent>)`, tested with recorded responses. An event or line above 1 MiB, a response above 16 MiB, malformed JSON, or an end of stream without a final event gives `Protocol`.

A turn that ends with `Other` or `Refused` stops the loop and shows the reason.

### Transport

`host.Http` runs one worker task per stream. The task owns the linear `http.HttpStream`, and passes chunks through a bounded channel to `poll`, which uses `try_recv` and so never blocks. `cancel` fires the task's `CancelToken`; the task closes the stream. Connecting may take 10 seconds, and 120 seconds without any byte is a `Timeout`.

- Only `https` is accepted, except for loopback addresses, so that local servers work.
- Redirects are errors, because following one could send the key elsewhere.
- The TLS implementation of the compiler distribution is unaudited, and its authors advise against production use. The first live request of an installation shows this once. `base_url` may point to a local TLS-terminating proxy instead.

### Retries

The agent retries `RateLimited`, `Overloaded`, `Transport` and `Timeout` only when no event has arrived yet: up to 4 times after 1, 2, 4 and 8 seconds, or after `retry_after_ms` if it is longer, at most 60 seconds. Each delay is multiplied by a factor from 0.75 to 1.25 drawn from the run seed. After the first event, a failure ends the turn, because a retry would show text twice.

### LlmReplay

`LlmReplay(script, seed)` answers the n-th `open` with the n-th scripted reply. It splits texts at pseudo-random UTF-8 boundaries of 1 to 24 bytes and returns `Pending` between them according to the schedule of [RFC-0013](RFC-0013-deterministic-replay.md#seeded-decisions). It fails with `Protocol` when the script is exhausted, or if a reply declares `expect_last_tool` and the request's last tool result is from another tool.

### Local

`Local` wraps `bloodtorch`'s `Session`, `Tokenizer` and `ChatFormat`. Each `poll` produces at most one token, so the interface stays responsive between tokens. Tool calls are read from the text form `<tool_call>{"name":..,"arguments":..}</tool_call>`, which Qwen2.5 models are trained to produce. Malformed blocks are returned as text. The package is native only and is not part of `hemoterm.wasm`, whose size budget excludes model weights.

### Failure modes

| Failure | Response |
|---|---|
| `key_env` unset | `Config`, naming the variable, before any connection |
| HTTP 401 or 403 | `Auth`; no retry |
| HTTP 400 that reports context length | `ContextTooLong` |
| Error body contains the key | Error bodies are cut to 500 characters and the key's value is replaced by `[key]` |
| Stream task is slow | `poll` returns `Pending`; the interface keeps running |

## Alternatives Considered

- **One wire format.** Half the work, since many servers accept `chat`. Rejected: the PRD asks for providers in the plural, and signed reasoning must round-trip exactly in `messages`.
- **Poll the socket from the main loop.** No threads. Rejected: DNS and connect block in the library, which would freeze the interface.
- **A C TLS library.** Audited. Rejected by the no-FFI rule of RFC-0001; a local proxy gives users the same choice.
- **Retry after partial output.** Rejected: output differs between attempts.

## Drawbacks

- Two parsers follow two external formats that change without notice.
- Servers without TLS 1.3 cannot be used directly.
- Local generation blocks for one token at a time, which may exceed a frame on slow machines.

## Migration / Rollout

`LlmReplay` first, then the parsers against fixtures, then the transport, then `Local` when `bloodtorch` has a release.

## Testing Strategy

- Recorded responses per wire format: text, one and two tool calls, empty arguments, usage, error event, early close, unknown event. Each is fed whole, byte by byte, and in 100 random chunkings with equal results.
- A loopback server covers 401, 429 with `retry-after`, 529, a redirect, a stall and a mid-stream reset.
- The key's value is searched for in the session file, the frames, the child environment and all error texts of the run. It must not appear.
- `cancel` closes the connection within 1 second, observed by the server.
- Retry timing under a virtual clock is exact for a fixed seed.
- `Local`: greedy output for one prompt equals the `bloodtorch` command line's.

## Open Questions

- **OPEN QUESTION OQ-4 (owner: AbdelStark, resolve in the M4 local provider issue):** does `ChatFormat` in `bloodtorch` render tool schemas and tool results, or must `local/` render them?

## References

- PRD section 2 (`LlmStream`), M4.
- WHATWG HTML, server-sent events.
