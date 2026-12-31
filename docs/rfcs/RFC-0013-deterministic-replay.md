# RFC-0013: Deterministic replay and fault schedules

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M3 (faults), M4 (record, replay)

## Summary

A run is determined by a scenario file and a 64-bit seed. The scenario fixes the workspace, model replies, command results and user input. The seed fixes chunk boundaries, delays and injected faults. The same pair gives the same frames and the same session bytes natively and on wasm32. Live runs can be recorded and replayed.

## Motivation

PRD section 1 names bugs that are "hard to reproduce deterministically" as a problem to solve. Section 4 asks for a "bloodline-compatible deterministic replay flag (`--seed`)", section 2 for share links with a scenario and a seed, and M3 for tests under `bloodline` fault schedules.

## Goals

- One implementation of scripted layers serves CI, the CLI and the browser.
- A crash found under a seed is found again under that seed.
- Replaying a recording proves that the current build still behaves the same.

## Non-Goals

- Making live providers, clocks or commands deterministic.
- Shrinking failing scenarios. `bloodline` provides that for its schedules.

## Proposed Design

### Scenario, `hemoterm.scenario/1`

```json
{
  "schema": "hemoterm.scenario/1", "id": "fix-typo", "title": "Fix a typo and undo it",
  "size": {"rows": 24, "cols": 80}, "start_ms": 1767052800000,
  "workspace": [{"path": "README.md", "text": "Helo\n"}],
  "replies": [{"parts": [{"text": "Fixing it."}, {"tool": "edit", "args": {"path": "README.md", "old": "Helo", "new": "Hello"}}], "stop": "tool_use"},
              {"parts": [{"text": "Done."}], "stop": "end_turn"}],
  "commands": [{"command": "make test", "output": "ok\n", "exit": 0, "ms": 300}],
  "input": [{"at_ms": 0, "text": "fix the typo\r"}, {"at_ms": 900, "text": "y"}, {"at_ms": 2000, "text": "/undo\r"}],
  "extensions": [],
  "faults": {"crash_ppm": 0, "store_error_ppm": 0, "llm_error_ppm": 0}
}
```

`input` times are virtual milliseconds. A command that is not listed exits with 127 and says that commands are simulated. In the browser, `input` is a demonstration that the visitor can take over by typing.

| Field | Rule |
|---|---|
| `schema`, `id`, `title`, `size`, `start_ms` | Required. Everything else may be left out and is then empty or 0 |
| `id` | 1 to 32 characters of `a-z`, `0-9` and `-` |
| `size` | 1 to 1000 rows and columns |
| `start_ms` | The wall clock at the start |
| `workspace` | Files by their path in the workspace. A path is given once, and is not a directory of another path |
| `replies[].parts` | Each part is either `text`, or `tool` with `args`, which is any object. Calls get the ids `c1`, `c2` and so on, in the order of the file |
| `replies[].stop` | `end_turn`, `tool_use`, `max_tokens` or `refused` |
| `replies[].expect_last_tool` | Optional, see [RFC-0011](RFC-0011-model-providers.md#llmreplay) |
| `commands[].ms`, `input[].at_ms` | At most one hour. `at_ms` counts from the start and never decreases |
| `extensions` | Must be empty until [RFC-0012](RFC-0012-sandboxed-extensions.md) is implemented |

A scenario runs with the approval mode `ask`. It ends when the App waits for input and none is left, or when the App quits.

### Layers

`LlmReplay`, `Store.Memory`, `Proc.Script`, `SessionLog.Memory` and `Render.Capture` implement the services. They live in the core with `caps: []`, so all targets run the same code. The virtual clock advances to the time requested by `Wake`, or to the next input, whichever comes first.

### Seeded decisions

Decisions use a keyed function, not a stream, so that one decision does not shift the others. It is the `draw(seed, id, lane)` function of `bloodline` RFC-0002, three rounds of the SplitMix64 finalizer. `parity/vectors/draw.tsv` carries that RFC's five test vectors. The function is 10 lines and is implemented in `tx` until `bloodline` can be imported, because `Store.Faulty` needs it and `tx` depends on no other package.

`id = kind << 56 | n`:

| Kind | Decision | n |
|---|---|---|
| 1 | Chunk length, 1 to 24 bytes (lane 0); `Pending` events before it, 0 to 3 (lane 1) | chunk ordinal in the run |
| 2 | Store fault | store operation ordinal |
| 3 | Log fault | append ordinal |
| 4 | Model fault | stream ordinal |
| 5 | Retry jitter | retry ordinal |

### Faults

The layers `Store.Faulty` and `SessionLog.Faulty` wrap any other layer and act at one operation:

- `crash`: the operation does or does not take effect, chosen by lane 1; everything afterwards fails; unsynced log bytes are cut at a point chosen by lane 2. An append that does not take effect leaves its line unsynced, so part of it may remain. The operation ordinals go on after a restart, so that the same crash does not come again. The harness then drops the App's state through `App.close` with failing services, reopens the session, and runs recovery.
- `error`: the operation fails and has no effect.

In a scenario, `store_error_ppm` counts for the store and for the session log, because both write to the same disk. `crash_ppm` and `store_error_ppm` together are at most 1,000,000. After a crash, recovery itself meets no fault, and the run goes on with the next input at the same virtual time. With `llm_error_ppm`, a request fails with `Overloaded` before its first event. The scripted reply is not used up, so the repeated request gets it.

An exhaustive mode ignores probabilities and faults operation `k` for a given `k`. The crash test of [RFC-0007](RFC-0007-linear-patches-and-commit.md#testing-strategy) uses it and needs no sibling project.

### Bloodline adapter

`parity/bloodline/` runs the commit protocol as a `bloodline.Protocol` with one node. `Store` and `SessionLog` are implemented on `bloodline.Disk`:

| File id | Content |
|---|---|
| 0 | Session log |
| 1, 2 | Two data slots for the file being edited |
| 3 | One sector naming the active slot, which models the atomic rename |

`boot` runs recovery and checks the invariants of RFC-0007. `on_request` performs one edit, abort or undo, chosen by the request argument. This exercises torn sectors and lost writes, which the simpler faults do not model. A failing seed can be shrunk with `bloodline`.

### Recording, `hemoterm.trace/1`

`--record FILE` writes JSON Lines: a header (build id, size, workspace digests, configuration without secrets), then each `Event` with its time, each stream event, each child poll result, each store load digest and content, and a closing line with the SHA-256 of all frame bytes and the final session chain. `hemoterm replay FILE --check` feeds these back and compares the two hashes; `/replay FILE` shows the run without executing anything.

A trace contains file contents and model output. It is created with mode 0600, and the CLI says what it contains. The provider key is not in it.

### Invariant

| ID | Invariant |
|---|---|
| INV-REPLAY | For equal build source, scenario and seed, the concatenated frame bytes and the session bytes are equal on every supported target |

### Failure modes

| Failure | Response |
|---|---|
| A replayed run asks for something the trace does not have | `Diverged`, with the event index, expected and actual; exit code 6 |
| Unknown schema or field | Exit code 2; nothing runs |
| Trace from another build | Allowed. A hash difference is reported as a behaviour change, with both build ids |

## Alternatives Considered

- **Record frames only.** Enough for a video, but it cannot test new code.
- **Depend on `bloodline` for all fault injection.** Rejected: it has no code yet, and crash safety must be testable in M3.
- **A sequential random stream.** Rejected for the reason given above; `bloodline` made the same choice.
- **Recorded traces as test fixtures from live models.** Allowed, but scenarios written by hand are smaller and state their intent.

## Drawbacks

- Scenario files are written by hand.
- `INV-REPLAY` freezes details such as frame pacing; a change to them changes hashes in many golden files.

## Migration / Rollout

Fault layers and the exhaustive mode land in M3, scenarios and recording in M4. The browser uses scenarios in M5.

## Testing Strategy

- `draw` matches the five vectors on both targets.
- Ten scenarios with 100 seeds each give equal hashes on Linux x86-64, macOS arm64 and wasm32.
- Record a scripted run, replay with `--check`: equal. Change one reply in the trace: `Diverged` at that event.
- 10,000 seeds with `crash_ppm` at 20,000 violate no invariant of RFC-0007 and RFC-0008.
- The bloodline adapter passes 5,000 seeds on its `default` and `storm` profiles.

## Open Questions

None.

## References

- PRD sections 1, 2, 4; M3; FR8.
- `bloodline` RFC-0002 (keyed randomness), RFC-0004 (disk).
