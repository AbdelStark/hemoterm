# Evidence

Small programs that were run before the specification was written, to check that its riskiest decisions work with the pinned tools. They are not the implementation. They are kept so that a reader can repeat the checks, and can be deleted when the implementation covers them.

All runs: 2026-12-30, macOS on arm64, Blood 0.0.28, Lean 4.37.0, Node.js 24.22.1. Nothing here has run on Linux, on x86-64 or in a real terminal window.

## Repeat

```sh
cp -R docs/spec/evidence /tmp/evidence && cd /tmp/evidence
blood pkg lock
blood test grid                 # emitter against the vt emulator
blood test fx                   # effects, linear values across services
blood check --all-errors        # 11 definitions in refused/ must be refused, nothing else
lean Feasibility.lean           # with leanprover/lean4:v4.37.0
python3 docs/spec/evidence/interfaces.py /tmp/ifaces && cd /tmp/ifaces && blood check   # from the repository root
```

## Results

| Question | Check | Result |
|---|---|---|
| Does the emitter design of RFC-0003 draw correctly? | 300 seeds of 12 frames, 12x31 cells, ASCII, CJK, emoji, combining marks, bold and color; output applied to the first-party `vt` emulator | Equal grids in all 3,600 frames |
| Can such a test miss bugs? | Remove the rule that distrusts the cursor after unstable glyphs | Not detected, because `vt` uses the same width table. This is why RFC-0015 adds a hostile terminal |
| | Remove the style reset | Detected |
| Do native and wasm32 agree? | 4 seeds of 2,000 frames at 80x24, hash of all bytes | Equal |
| Is an import-free module possible? | Link emitter, `md` and `fuzzy` for `wasm32-unknown-unknown` | 0 imports; 217,817 bytes after `gzip -9` |
| Can linear values cross service calls? | `effects/`: stage, ask, log, commit; `App` holds the pending patch | Compiles; test passes |
| Are the required misuses refused? | `refused/`, 11 cases | 11 refused, with the codes listed in RFC-0015 |
| Can the three theorems be proved without Mathlib? | `Feasibility.lean`, reduced forms | Checks; no `sorry`; axioms within the allowed list |
| Is the terminal restored after a crash? | `terminal-exit/` in a pseudo-terminal: bounds trap, SIGTERM, SIGHUP, SIGINT | Exit bytes written and mode restored in all four |
| Do the specified interfaces fit together? | `interfaces.py` extracts the Blood blocks of the data model and RFCs 0002 to 0012, adds stub bodies, and type-checks four packages | Accepted |

## Indicative measurements

One run on one arm64 macOS machine. They informed the budgets and are not results to quote.

| Measurement | 80x24 | 160x48 |
|---|---|---|
| Frame with one changed cell | 3.2 microseconds | 13.4 microseconds |
| Full repaint | 12.9 microseconds | 39.6 microseconds |
| Bytes of a full repaint | 2,044 | 7,924 |
| Bytes per 5-character delta, without scrolling and frame envelope | 11.3 | not measured |

## Limits

- The Lean file covers cells of one row. It does not model the cursor, the pen, bytes, erasing or scrolling.
- The prototype emitter has no scroll hint and no synchronized output.
- The WebAssembly build used a local linker setup, which is not included.
- `hematome`, `bloodline`, `bloodtorch` and `sanguine` had specifications but no code, so nothing was tested against them.
- Network streaming, child processes and approval were designed from the standard library's source and not run.
