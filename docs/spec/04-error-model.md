# 04 Error model

## Classes

| Class | Meaning | Handling |
|---|---|---|
| Tool error | The model asked for something that cannot be done | Becomes the tool result. The turn continues |
| Turn error | The turn cannot continue | Notice; back to `Idle`. `run` exits with 3 or 4 |
| Session error | The log cannot be written | The App becomes read-only |
| Start error | Wrong options, configuration, policy, or locked session | Message and exit code 1 or 2 before the interface opens |
| Defect | An assertion or bounds check failed | Blood trap, terminal restored, exit code 101 |

Errors are enum values and travel with `fails`. Code that ignores one must write `catch`. There is no catch-all that turns a defect into an error.

## Codes

Each error shown to a person or a script has a code, a short sentence and, where one exists, the next step. Codes do not change meaning and are not reused.

| Code | Source | Message says |
|---|---|---|
| HT201 | `PathError` | Which rule the path breaks |
| HT202 | `PatchError.NoMatch` | Text not found; whether it matches without whitespace |
| HT203 | `PatchError.Ambiguous` | Number of matches |
| HT204 | `PatchError.NoChange`, `Binary`, `TooLarge` | The reason |
| HT205 | `ToolError.Stale` | File changed since it was read; read it again |
| HT206 | `ToolError.Unread` | File exists and was not read |
| HT207 | `CommitError.Conflict` | File changed since the edit was prepared; nothing written |
| HT208 | `CommitError.Store`, `StoreError` | Operation and system error |
| HT209 | `CommitError.Unknown` | Outcome unclear; where the undo record is |
| HT210 | Undo without target | Nothing to undo on this branch |
| HT301 | `LogError` | Session is now read-only, and why |
| HT302 | Chain or line invalid | Line number; opened read-only |
| HT303 | Torn tail | Number of bytes moved to the `.torn` file |
| HT304 | Lock held | Session id |
| HT305 | `SignError` | Session closed without signature |
| HT401 | `ProcError` | Command could not start |
| HT402 | Timeout | Limit, and that the group was killed |
| HT403 | Unknown tool or bad arguments | Name, and the first invalid field |
| HT404 | Denied | Who denied: user, policy rule, mode |
| HT501 | `LlmError.Config`, `Auth` | Variable or provider name; never the key |
| HT502 | `RateLimited`, `Overloaded` | After the last retry |
| HT503 | `Transport`, `Timeout` | Host name and phase |
| HT504 | `Protocol` | Position in the stream |
| HT505 | `ContextTooLong` | Suggests `/fork` from an earlier node |
| HT506 | `BadRequest` | First 500 characters of the reply, key removed |
| HT507 | `LlmError.Quota` | Account limit reached; not retried |
| HT601 | Extension manifest invalid | JSON path and rule |
| HT602 | Load refused by `hematome` | Its error name, such as `NotGranted` |
| HT603 | Call failed | Trap, fuel or result, with the tool name |
| HT604 | Authority grew on reload | The added grants |
| HT701 | Option or configuration invalid | Field and expected form |
| HT702 | Policy invalid | Rule index |
| HT703 | Not a terminal | Suggests `run` |
| HT801 | Scenario or trace invalid | Field |
| HT802 | `Diverged` | Event index, expected, actual |

Text for people looks like `error[HT205]: src/a.blood changed since it was read; read it again`. JSON events carry `code` and `message`. The model receives the same sentence without the code.

## Rules

1. A failed operation leaves its subject unchanged or says otherwise (`HT209` is the only case).
2. Every error path consumes the linear values it holds. The compiler checks this.
3. Messages name files, limits and rules. They do not contain file contents, command output, keys or environment values.
4. Retries exist only for model requests before the first event ([RFC-0011](../rfcs/RFC-0011-model-providers.md#retries)).

## Recovery at start

Opening a session runs these steps in order, and each is safe to repeat:

1. Take the lock.
2. Cut a torn tail and keep its bytes.
3. Verify the chain. Stop at read-only if it is broken.
4. Close open intents by comparing digests ([RFC-0007](../rfcs/RFC-0007-linear-patches-and-commit.md#recovery)).
5. Add results for interrupted tool calls.
6. Remove temporary files of this session.

A read-only session can be viewed and verified. It accepts no prompts.
