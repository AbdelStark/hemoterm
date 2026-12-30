# 08 Performance budget

## Principle

What the user feels is the delay between a key press and the changed screen, and flicker. Both depend on computing a frame well within a display refresh and on sending few bytes. Bytes and sizes are exact and gate merges. Times warn ([RFC-0018](../rfcs/RFC-0018-benchmarks.md)).

## Hard budgets

| Metric | Budget | Basis |
|---|---|---|
| Bytes per 5-character delta, `stream-text`, median | 40 | Prototype: 11 for the text, plus up to 28 for envelope and cursor |
| Bytes per frame, `one-cell`, median | 45 | Envelope, one move, style, glyph |
| Bytes per frame, `scroll`, 80x24, median | 200 | One new line of 80 cells, scroll region, envelope |
| Bytes of `full-repaint`, 80x24 | 4,096 | Prototype: 2,044 with little styling |
| Bytes of an unchanged frame | 0 | RFC-0003 |
| `hemoterm.wasm`, gzip -9 | 700 KiB | Prototype with markdown and fuzzy: 213 KiB; the agent and `hematome` are estimated |
| Grid memory, 160x48, both buffers and tables | 1 MiB | 7,680 cells twice |
| Tree memory, 100,000 records | 16 MiB | About 160 bytes per record without bodies |

The budgets for `hemoterm.wasm` and memory are estimates. The issue that first measures each one may correct it once in `bench/budgets.json`, with the measurement in the pull request. After that, raising a budget needs its own justification.

## Soft budgets

On the CI runner; a miss warns and must be explained before a release.

| Metric | 80x24 | 160x48 |
|---|---|---|
| Diff, `one-cell`, native, median | 10 microseconds | 40 microseconds |
| Diff, `full-repaint`, native, median | 40 microseconds | 150 microseconds |
| p95 to median | at most 2 | at most 2 |
| wasm32 to native | at most 3 | at most 3 |
| Key to frame bytes, native, p95 | 5 ms | 5 ms |
| Longest `App.step`, except extension calls | 8 ms | 16 ms |
| Load a session with 100,000 records | 2 s | |

## Rules in the design

- Rows are compared by content before cells. Unchanged rows cost one comparison.
- Layout is cached per block, width and revision. A delta lays out only the open block.
- The renderer reuses its two grids. Frames do not allocate cells.
- At most one frame per 16 ms during streaming.
- The session tree keeps parents and offsets in memory, not bodies.

## Measuring

`blood run bench` runs all workloads; `--only stream-text` runs one. Investigations start with the workload that regressed, then `blood` self-profiling. An optimization changes only implementation paths, keeps the bytes equal and reports before and after for all workloads ([change isolation](../rfcs/RFC-0015-parity-and-change-isolation.md#change-isolation)).
