# Frame bytes

`bench` measures the RFC-0018 frame workloads at 80x24 and 160x48. Byte counts are exact. Times and memory are out of scope here.

`blood run` takes program arguments after `--`:

```sh
blood run --release bench -- --json
blood run --release bench -- --only stream-text --json
blood run --release bench -- --json --out /tmp/hemoterm-bench.json
```

Each stream workload reports `bytes_per_delta`. The others report `bytes_per_frame`. The method is 200 warmup frames, 2,000 measured frames, and 10 runs. Content comes from fixed seeds, so two runs of the same commit write equal byte figures.

`node bench/bytes.mjs` runs the release bench and fails when a median exceeds `bench/budgets.json`. Raising a budget is a reviewed change to that file. The first measurement of a budget may correct it once.

Hard budgets from the specification, before that first correction:

| Workload | Size | Metric | Budget |
|---|---|---|---|
| `stream-text` | 80x24 | median bytes per delta | 40 |
| `one-cell` | 80x24 | median bytes per frame | 45 |
| `scroll` | 80x24 | median bytes per frame | 200 |
| `full-repaint` | 80x24 | bytes | 4,096 |
| unchanged frame | | bytes | 0 |

An unchanged frame still emits 0 bytes. `blood test` covers that case.
