# RFC-0015: Parity testing and change isolation

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M2

## Summary

Blood is compared with Lean on golden files and random inputs, natively and on wasm32. Frames are also checked against two terminals: an independent emulator and a hostile one. Misuse that must not compile has its own test harness. A pull request may change the specification or the implementation, not both.

## Motivation

FR8 requires every Blood change to match the Lean byte streams and undo transitions on golden and random inputs, with `spec/` read-only during optimization. FR3 requires negative compile tests, which Blood's test runner does not offer. M2 and M3 name the fuzz runs.

## Goals

- A mismatch is reported as a frame and a cell, not as a hash.
- A gate that has stopped detecting anything is noticed.
- An optimization cannot quietly redefine correct behaviour.

## Non-Goals

- Proving that Blood equals Lean.

## Proposed Design

### Layout

```
parity/
  golden/{diff,patch,session,width}.jsonl     written only by the Lean executable
  vectors/draw.tsv
  gen/                                        Blood: random cases and their outputs
  term/                                       Blood: hostile reference terminal
  refused/<case>.blood, <case>.ok.blood
  mutants/*.patch
  bloodline/                                  separate workspace member, RFC-0013
  gates.mjs  refused.mjs  isolation.mjs  wasm.mjs
```

### Comparisons

| Kind | Case | Compared |
|---|---|---|
| diff | `prev`, `next`, cursors, hint, caps | Exact bytes |
| patch | file, request | Patch, result, inverse, result of the inverse |
| session | list of records, with forks and head moves | File bytes, all paths, the head and the undo target |
| width | ranges | Width of each scalar and of each emoji test line |

The generator draws grids with ASCII, CJK, emoji and combining clusters, styles, scrolls, resizes, and edits near the last column. It favours small differences, since a random pair of grids differs everywhere and tests little. Blood writes cases and results; `lake exe hemoterm-spec check` recomputes them.

For the two terminals, every generated diff case is also applied to `vt.Terminal` and to `parity.term` with 3 adversary seeds, and the resulting grid is compared with `next`.

| Trigger | Targets | Volume |
|---|---|---|
| Pull request | native Linux, wasm32 | All golden files; 2,000 diff, 1,000 patch, 200 session cases |
| Pull request | native macOS | Golden files |
| Nightly | all | 200,000 diff, 50,000 patch, 5,000 session cases |

The seed of a random run is the CI run number and is printed. A mismatch prints the seed, the case, the first differing byte, and the decoded operations around it.

### Refused programs

Each case is one file that starts with directives:

```blood
// expect: linear_not_consumed
// at: drops_patch
```

The harness builds a temporary member that depends on the core, runs `blood --json check --all-errors`, and requires one refused definition with that code and name. Its twin `<case>.ok.blood` fixes the mistake and must pass. All matching of compiler text is in one function, because the wording may change with a compiler upgrade.

Required cases:

| Case | Code observed with 0.0.28 |
|---|---|
| Dropped `PendingPatch` | `linear_not_consumed` |
| `PendingPatch` dropped on an error path | `linear_not_consumed` |
| Dropped `ChildHandle` | `linear_not_consumed` |
| `ChildHandle` reaped twice | `use_after_move` |
| Dropped `App` | `linear_not_consumed` |
| Commit of an unlogged patch | `type_mismatch` |
| Forged `LoggedPatch`, forged `PendingPatch` | `privacy_violation` |
| `Render.present` without `needs` | `service_wiring` |
| Standard output from the core | `service_wiring` |
| `std.Unsafe` from the core | `service_wiring` |

### Mutants

At least 20 small patches each insert one bug, such as a missing style reset, an off-by-one erase, a stable set that includes emoji, an undo that skips the digest check, or a commit before the log. Each must be caught by the pull-request volume of some gate. The prototype showed why: removing the cursor-trust rule went unnoticed by `vt`, which led to the hostile terminal.

### Change isolation

*Oracle paths*: `spec/**`, `parity/golden/**`, `parity/vectors/**`, `docs/rfcs/**`. *Implementation paths*: `tui/**`, `tx/**`, `session/**`, `agent/**`, `ext/**`, `web/**`, `host/**`.

`isolation.mjs` fails a pull request that touches both, unless it has the label `spec-change`. Such a pull request must name the RFC sentence it changes. `CODEOWNERS` assigns oracle paths to maintainers. A change of behaviour thus takes two steps: the specification with new golden files, then the implementation. Between the two, the affected golden cases are listed in `parity/pending.txt`, which must be empty for a release.

### Failure modes

| Failure | Response |
|---|---|
| The Lean executable crashes or exceeds 10 minutes | The gate fails; it is never skipped |
| A wasm instance traps | The case is reported and the instance is discarded |
| A mutant no longer applies | The gate fails until the patch is refreshed |

## Alternatives Considered

- **Compare only final grids.** Allows more freedom to optimize. Rejected: FR8 asks for byte streams.
- **Generate cases in Lean.** Equivalent. Rejected: the Blood generator also has to run in the browser build.
- **Commit bugs behind flags instead of patches.** Rejected: test-only bugs would ship in the source.

## Drawbacks

- Byte parity blocks optimizations that change output, even good ones, until the specification moves.
- With one maintainer, the label is a reminder more than a barrier.

## Migration / Rollout

`refused.mjs` and `gates.mjs` arrive with the workspace. Golden comparison starts in M2 for `diff` and `width`, and in M3 for `patch` and `session`.

## Testing Strategy

- One fixture that must fail for each gate and each comparison kind.
- `isolation.mjs` on path lists: oracle only, implementation only, both, both with label.
- The mutant run itself.

## Open Questions

None.

## References

- FR3, FR8; M2, M3.
- W. McKeeman, "Differential Testing for Software", Digital Technical Journal, 1998.
