# 07 Testing strategy

## Which method for which risk

| Risk | Method | Where |
|---|---|---|
| The algorithm is wrong | Lean proof | `spec/` |
| The Blood code differs from the model | Byte comparison on golden and random cases | `parity/` |
| The model differs from terminals | Independent emulator, hostile terminal, manual survey | `parity/term`, M2 issue |
| Misuse compiles | Refused programs with accepted twins | `parity/refused` |
| Crash leaves bad state | Fault at every operation; SIGKILL; `bloodline` | `tx`, `parity/bloodline` |
| Targets differ | Same cases natively and on wasm32 | `parity/` |
| Hidden authority | Capabilities, source gates | compiler, `parity/gates.mjs` |
| External formats change | Recorded responses; manual smoke test per release | `agent`, release checklist |
| Tests detect nothing | Mutants | `parity/mutants` |

## Levels

| Level | Runs | Time budget in CI |
|---|---|---|
| Unit and property tests, next to the code as `*_tests.blood` | Every pull request | 3 minutes |
| Golden and random parity, refused programs | Every pull request | 10 minutes |
| Scenarios through the real binary and a pseudo-terminal | Every pull request | 5 minutes |
| Browser | Every pull request that touches `web` or `site`, and the default branch | 10 minutes |
| High-volume parity, 10,000 fault seeds, mutants | Nightly | 2 hours |
| Terminal survey, live provider, screen reader | Each release, by hand, recorded | |

A pull request runs mutants only for the subsystem it changes.

## Rules

1. A random test prints its seed and can be repeated with one command. The seed is new in each CI run.
2. A bug fix adds the failing case to the golden or regression set first.
3. Tests use in-memory layers unless they test a native layer.
4. No test uses the network beyond the loopback interface. No test needs a key.
5. A flaky test is a defect. It is not retried.
6. Expected values come from the specification or the Lean executable, not from running the code under test.
7. Every invariant in [03-data-model](03-data-model.md#invariants) names its test, and a CI script checks that a test with the invariant's id exists.

## Fixtures

| Set | Source |
|---|---|
| `parity/golden` | Lean executable |
| `agent/fixtures/messages`, `agent/fixtures/chat` | Hand-written from the public format documentation, without account data |
| `site/scenarios` | Hand-written; also used by `e2e` |
| `ext/fixtures` | Small guests in WAT with their manifests |

## Live smoke test

Before a release, a maintainer runs a fixed task with one provider per wire format and with the local backend: read a file, edit it, run a command, undo. The checklist records version, date, provider format and result. It is manual because CI has no keys.

## What tests do not show

Passing tests do not show that a real terminal draws what `vt` draws, that the provider will not change its format, or that a disk keeps data after a successful sync. The first two have manual checks. The last is an assumption.
