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
    Opaque { wire: str, json: str }
    Usage { input: u64, output: u64 }
    Done { stop: StopReason }
    Failed { error: LlmError, retry_after_ms: Option<u32> }
}
@derive(Copy, Eq, Show) pub enum StopReason { EndTurn, ToolUse, MaxTokens, ContextFull, Refused, Other }
@derive(Copy, Eq, Show) pub enum LlmError { Config, Auth, Quota, RateLimited, Overloaded, BadRequest, ContextTooLong, Transport, Protocol, Timeout, Cancelled }
```

Event order: any number of parts, each `Text* PartEnd?`, or `ToolStart ToolArgs* PartEnd`, or `Opaque`; `Usage` at any point, with totals for the reply so far that replace earlier ones; then exactly one `Done` or `Failed`. `PartEnd` after a text keeps it apart from a text that follows, because a provider that signs reasoning compares the blocks of earlier replies. If the provider leaves a tool call open at the end, the parser closes it. Two calls of a reply with the same id are a `Protocol` error. Tool arguments are parsed only after `PartEnd`. Reasoning text is not shown. When a provider requires it back, it travels as `Opaque`, is stored in the session, and is returned byte for byte, including parts whose text is empty. `wire` names the format that it belongs to, and a request in another format leaves it out.

### Append-only requests

Some providers sign reasoning together with everything before it: the system text, the tool list and all earlier messages. A later request that changes any of these is rejected, or continues from reasoning about content that no longer exists. hemoterm therefore treats a conversation as append-only.

- INV-PREFIX: a request that contains an opaque part repeats, unchanged and in order, the system text, the tool list and the messages that preceded the part when it was produced.

The session tree gives this for messages, because a path never changes. The system text and tool list can change: through `/ext`, a new configuration, or `/model`. Each `assistant` record therefore stores `epoch`, the SHA-256 of provider name, model id, system text and serialized tool list. A request includes opaque parts only from the replies after the last change of `epoch` on the path, up to the present, and only if that epoch is the current one. Text, tool calls and results are always included. An opaque part of an interrupted reply is stored only if it was complete, and so is a tool call.

Each call in a request is followed by exactly one result. A path can lack one, because the head can move to a place between a reply and its results. The request then says `interrupted` for that call. A reply that has nothing left to send is left out.

Reasoning from before a change is thus lost to the model. This is the price of loading an extension in the middle of a session, and the `/ext` confirmation says so.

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
| Key header | `x-api-key`, plus `anthropic-version: 2026-10-21` | `authorization: Bearer` |
| System text | `system` | First message, with role `system` |
| Output limit | `max_tokens` | `max_completion_tokens`; `max_tokens` is deprecated and some models refuse it |
| Tool results | `tool_result` blocks at the start of a `user` message | One message with role `tool` for each. There is no error flag, so the text of a failed call starts with `error: ` |
| Reasoning | `thinking` and `redacted_thinking` blocks, returned as `Opaque` | Not returned |
| Stream | Server-sent events with typed content blocks | Server-sent events with choice deltas, ended by `[DONE]` |
| Tool arguments | `input_json_delta` | `tool_calls[i].function.arguments`. Calls can interleave and have no end of their own, so the second and later ones, and text after a call, wait for the end of the reply |
| Usage | `message_start` and `message_delta`, cumulative. The input includes tokens read from and written to a cache | Asked for with `stream_options.include_usage`; in a chunk without choices before `[DONE]` |
| Unknown event types | Ignored, as are unknown block and delta types | Ignored fields |
| Unknown stop reason | `Other` | `Other` |
| Errors inside a stream | `error` event, mapped by its `type` | `error` object in a chunk |
| Status | Checked against the public documentation on 2026-12-31 | Checked against the public documentation on 2026-12-31 |

| `StopReason` | `messages` | `chat` |
|---|---|---|
| `EndTurn` | `end_turn`, `stop_sequence` | `stop` |
| `ToolUse` | `tool_use` | `tool_calls` |
| `MaxTokens` | `max_tokens` | `length` |
| `ContextFull` | `model_context_window_exceeded` | none |
| `Refused` | `refusal` | `content_filter` |

A `chat` reply can also carry a `refusal` text. It is shown like other text.

Errors have a `type` and sometimes a code, in `error.details.error_code` or `error.code`. The message is for people and is never matched.

| `LlmError` | Type or code |
|---|---|
| `Auth` | `authentication_error`, `permission_error` |
| `Quota` | `billing_error`, `insufficient_quota`, or a code that contains `spend_limit`, `usage_limit` or `credit_balance` |
| `ContextTooLong` | Code `context_length_exceeded` |
| `RateLimited` | `rate_limit_error`, code `rate_limit_exceeded` |
| `Overloaded` | `overloaded_error`, `api_error`, `timeout_error`, `server_error`, `service_unavailable_error` |
| `BadRequest` | Anything else |

Code goes before type. Arguments of a call that are not a JSON object, for example because the reply was cut, are sent back as `{}`, because `messages` and some `chat` servers accept only objects. The result of such a call says that it did not run.

Sampling parameters such as temperature are not sent; the `messages` format rejects them.

The parsers are pure functions in `agent`, `fn WireParser.feed(mut p: WireParser, bytes: [u8], mut out: Vec<StreamEvent>)`, tested with fixtures. An event or line above 1 MiB, a response above 16 MiB, malformed JSON, or an end of stream without a final event gives `Protocol`.

Tool calls are executed only after `ToolUse`. After any other reason, each call in the reply gets the result `not run: <reason>`, and the turn ends with a notice.

### Transport

`host.Http` runs one worker task per stream. The task owns the linear `http.HttpStream`, and passes chunks through a bounded channel to `poll`, which uses `try_recv` and so never blocks. `cancel` fires the task's `CancelToken`; the task closes the stream. Connecting may take 10 seconds, and 120 seconds without any byte is a `Timeout`.

Four tasks start together with the event loop and wait for streams. The library cannot interrupt a name lookup or a connect, so a cancelled task can be busy for some seconds, and another one serves the next stream. At exit, hemoterm waits for such a task after it has restored the terminal.

`LlmError` tells the loop what to do. What the user has to know, such as the name of an unset variable or the text of the server's error, is a note. The event loop takes notes with `Connections.take_note` and shows them as notices.

- Only `https` is accepted, except for `localhost`, `127.0.0.0/8` and `::1`, so that local servers work. Private addresses are allowed with `https`.
- Redirects are errors, because following one could send the key elsewhere.
- The TLS implementation of the compiler distribution is unaudited, and its authors advise against production use. The first live request of an installation shows this once, and creates the file `tls-notice` in the state directory to remember it. `base_url` may point to a local TLS-terminating proxy instead.

### Retries

The agent retries `RateLimited`, `Overloaded`, `Transport` and `Timeout` only when no event has arrived yet: up to 4 times after 1, 2, 4 and 8 seconds, or after `retry_after_ms` if it is longer, at most 60 seconds. Each delay is multiplied by a factor from 0.75 to 1.25 drawn from the run seed. After the first event, a failure ends the turn, because a retry would show text twice.

Status 402 gives `Quota`, 429 `RateLimited`; 408, 409 and 500 or above give `Overloaded`. If the response has `x-should-retry: false`, or a 429 names a spending limit in its error code, the error is `Quota` for 429 and `BadRequest` otherwise. Neither is retried. `retry-after` counts if it is a number of seconds, and at most as one hour. Apart from 200, 401 and 403, any other status is a `BadRequest`, a redirect too.

### LlmReplay

`LlmReplay(script, seed)` answers the n-th `open` with the n-th scripted reply. It splits texts and tool arguments at pseudo-random UTF-8 boundaries of 1 to 24 bytes and returns `Pending` between them, both from the draws of kind 1 of [RFC-0013](RFC-0013-deterministic-replay.md#seeded-decisions). A character that is longer than the piece is not cut. The layer has no clock, so a delay is a number of `Pending` events. It fails with `Protocol` when the script is exhausted, or if a reply declares `expect_last_tool` and the request's last tool result is from another tool.

### Local

`Local` wraps `bloodtorch`'s `Session`, `Tokenizer` and `ChatFormat`. Each `poll` produces at most one token, so the interface stays responsive between tokens. Tool calls are read from the text form `<tool_call>{"name":..,"arguments":..}</tool_call>`, which Qwen2.5 models are trained to produce. Malformed blocks are returned as text. The package is native only and is not part of `hemoterm.wasm`, whose size budget excludes model weights.

### Failure modes

| Failure | Response |
|---|---|
| `key_env` unset | `Config`, naming the variable, before any connection |
| HTTP 401 or 403 | `Auth`; no retry |
| HTTP 400 with the code `context_length_exceeded` | `ContextTooLong`. `messages` has no code for this, so there it is `BadRequest` |
| Error body contains the key | A note is cut to 500 bytes, and the key's value is replaced by `[key]` |
| Stream task is slow | `poll` returns `Pending`; the interface keeps running |

## Alternatives Considered

- **One wire format.** Half the work, since many servers accept `chat`. Rejected: the PRD asks for providers in the plural, and signed reasoning must round-trip exactly in `messages`.
- **Poll the socket from the main loop.** No threads. Rejected: DNS and connect block in the library, which would freeze the interface.
- **A C TLS library.** Audited. Rejected by the no-FFI rule of RFC-0001; a local proxy gives users the same choice.
- **Retry after partial output.** Rejected: output differs between attempts.
- **Announce changed tools in a later message instead of changing the tool list.** One provider supports this and it would keep earlier reasoning valid. Rejected for v0.1: it is specific to one format, and extensions change rarely within a session.
- **Never send reasoning back.** Simple. Rejected: within a tool loop the `messages` format requires it.

## Drawbacks

- Two parsers follow two external formats that change without notice.
- Servers without TLS 1.3 cannot be used directly.
- Local generation blocks for one token at a time, which may exceed a frame on slow machines.

## Migration / Rollout

`LlmReplay` first, then the parsers against fixtures, then the transport, then `Local` when `bloodtorch` has a release.

## Testing Strategy

- Fixtures per wire format: text, one and two tool calls, empty arguments, a call left open at the end, usage, error event, early close, unknown event, every stop reason. Each is fed whole, byte by byte, and in 100 random chunkings with equal results.
- A loopback server covers 401, 429 with `retry-after`, 529, a redirect, a stall and a mid-stream reset.
- The key's value is searched for in the session file, the frames, the child environment and all error texts of the run. It must not appear.
- INV-PREFIX: over random sessions with forks, head moves, model changes, extension loads and interrupts, a checker compares each request with those that produced its opaque parts.
- A reply cut at `MaxTokens` in the middle of a tool call runs nothing.
- `cancel` closes the connection within 1 second, observed by the server.
- Retry timing under a virtual clock is exact for a fixed seed.
- `Local`: greedy output for one prompt equals the `bloodtorch` command line's.

## Open Questions

- **OPEN QUESTION OQ-4 (owner: AbdelStark, resolve in the M4 local provider issue):** does `ChatFormat` in `bloodtorch` render tool schemas and tool results, or must `local/` render them?

## References

- PRD section 2 (`LlmStream`), M4.
- WHATWG HTML, server-sent events.
- Public documentation of the `messages` format: streaming, stop reasons, errors, versioning, and prefix checks on reasoning blocks; read on 2026-12-31.
- Public specification and error guide of the `chat` format; read on 2026-12-31.
