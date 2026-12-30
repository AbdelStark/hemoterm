# RFC-0018: Benchmarks

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M5

## Summary

One runner measures frame latency, bytes per token, memory, key-to-frame latency and module size on fixed workloads, natively and on wasm32, and writes versioned JSON. Byte counts and size are hard gates because they are exact. Times are reported and only warn.

## Motivation

PRD section 2 lists the metrics, FR9 the fixed dimensions and warmup counts, and section 6 the noise of shared CI machines.

## Goals

- Two runs of the same commit give identical byte, cell and size figures.
- Each time figure carries the spread and the machine it came from.

## Non-Goals

- Comparing with other terminal programs.
- Measuring the terminal emulator, the network or the model.

## Proposed Design

### Workloads

| Id | Content |
|---|---|
| `one-cell` | One changed cell per frame |
| `stream-text` | 2,000 deltas of 5 ASCII characters into markdown, with scrolling |
| `stream-code` | 2,000 deltas inside a code block |
| `stream-cjk` | 2,000 deltas of 2 CJK characters |
| `scroll` | One new line per frame at the bottom |
| `style-churn` | All cells change style |
| `full-repaint` | Invalidate and draw |
| `type` | A key press in the editor, from `Decoder.feed` to frame bytes |
| `tree` | Load and path queries on a session with 100,000 records |

Each frame workload runs at 80x24 and 160x48 with content from fixed seeds.

### Metrics

| Metric | Unit | Gate |
|---|---|---|
| Frame diff time; draw plus diff time | microseconds, median and p95 | warn |
| Bytes per frame and per delta | bytes, median, p95, total | hard |
| Key to frame bytes | microseconds, median and p95 | warn |
| Peak grid memory, peak tree memory | bytes, from the allocator's counters | hard, natively |
| `hemoterm.wasm` | bytes, raw and gzip -9 | hard |

"Key to frame" ends when the bytes are ready. It excludes the terminal, and the documentation says so.

### Method

200 warmup frames, then 2,000 measured frames, repeated 10 times in one process. The report has the median over all frames, the p95, and the interquartile range of the 10 medians. The native clock is `std.perf.now_ns`. On wasm32, the harness in Node.js times batches of 100 frames, because the module has no clock.

### Result file, `hemoterm.bench/1`

```json
{"schema":"hemoterm.bench/1","commit":"<40 hex>","build":"release","target":"native-linux-x64",
 "runner":{"cpu":"...","os":"...","ci":true},
 "toolchain":{"blood":"0.0.28","node":"24.x"},
 "results":[{"workload":"stream-text","rows":24,"cols":80,"warmup":200,"frames":2000,"runs":10,
   "diff_us":{"median":0.0,"p95":0.0,"iqr":0.0},"bytes_per_delta":{"median":0,"p95":0,"total":0}}]}
```

CI stores the file as an artifact. A release commits it to `bench/snapshots/<version>/`. The site shows the file of the deployed commit.

### Comparison

`bench compare OLD NEW` fails on any increase of a hard metric over its limit in `bench/budgets.json`, and prints a warning when a median time grows by more than 20 percent and by more than three times the larger interquartile range. Raising a budget is a reviewed change to that file.

### Failure modes

| Failure | Response |
|---|---|
| Unknown CPU | Recorded as `unknown`; the run is valid |
| Results from different runners | `compare` skips times and says so |

## Alternatives Considered

- **Gate on time.** Rejected: shared runners vary by more than the regressions of interest.
- **Count instructions.** Stable, but not available on both targets and hard to explain on a landing page.
- **A dedicated benchmark machine.** Better data. Rejected for v0.1 because of upkeep.

## Drawbacks

- A slow time regression below the threshold accumulates unnoticed. Release snapshots make it visible later.

## Migration / Rollout

The byte metrics and their gate are useful early and land with the emitter in M2. The rest lands in M5.

## Testing Strategy

- The runner twice on one commit: equal exact metrics.
- `compare` on made-up files: regression, improvement, noise, different runner, missing workload.
- Result files validate against `bench/schema.json`.

## Open Questions

None.

## References

- PRD section 2 (`bench`), FR9, section 6.
- [08-performance-budget](../spec/08-performance-budget.md).
