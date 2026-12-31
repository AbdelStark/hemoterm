# Scenarios

A scenario is a JSON file that fixes the workspace, the replies of the model, the results of commands, and what is typed. Together with a seed it decides a whole run. The same file and seed give the same frames and the same session log. [RFC-0013](rfcs/RFC-0013-deterministic-replay.md#scenario-hemotermscenario1) has the design and the rule for each field. The code is in `agent/scenario.blood` and `agent/playback.blood`. Only tests run scenarios. There is no command for them yet.

The files are in `site/scenarios`:

| File | Shows |
|---|---|
| `fix-typo.json` | Streaming, one edit with approval, `/undo` |
| `branches.json` | `/fork`, two branches, `/tree` |
| `long-output.json` | A command with 400 lines of output, a collapsed card, scrolling |

## Writing one

Start from `fix-typo.json`.

- `input` is what the terminal sends. Enter is `\r`, Esc is `\u001b`, and Page Up is `\u001b[5~`. `at_ms` counts from the start.
- The n-th request of the agent gets the n-th reply. A reply with a tool call has the stop `tool_use`, and the next reply answers the result.
- Changes and commands ask for approval, so the input needs a `y` or an `n` after each. A key counts only after the question was on the screen for 150 ms.
- A command prints its whole output at once and ends after `ms`. A command that is not listed exits with 127.
- Nothing waits in real time. The clock jumps to the next time that something happens.

The seed decides where the replies are cut into pieces, how long the pieces take, and which operations fail.

## Faults

Each number is how often something fails, in a million.

| Field | What fails |
|---|---|
| `crash_ppm` | The process stops at a file operation. The session opens again, is repaired, and goes on |
| `store_error_ppm` | An operation on a file or on the session log |
| `llm_error_ppm` | A request to the model, before the reply |

## Errors

A wrong file gives the name of the field and what it must be. The commands will show this with the code `HT801`.
