# AGENTS.md

For coding agents, and for people in a hurry. [CONTRIBUTING.md](CONTRIBUTING.md) is the long version and wins if the two differ.

## What this is

The design of a small coding agent for the terminal, a Lean 4 model of its renderer, and prototypes. **The agent does not exist yet**. The `tui` package holds the cell grid, the row emitter, the frame envelope, the input decoder, the keymap, the command parser, the prompt editor, the screen layout, the transcript line cache, streaming markdown, tool cards, pickers and the session tree view. The `agent` package holds the tools, the turn loop, the approval modes and a scripted model. Only tests run it. The `web` package builds `hemoterm.wasm` with test exports around the renderer and JSON diff cases. The `host` package opens the terminal, queries synchronized output, restores the terminal on exit, runs the event loop with a demo view, and holds the session log file, the file store, the command runner and the connections to model servers. The `bench` package measures frame bytes for the RFC-0018 workloads. Do not write documentation that describes the agent as if it ran.

## Which source wins

The specification ([SPEC.md](SPEC.md), `docs/spec/`, `docs/rfcs/`) and the Lean model in `spec/` over the code, the code over the README. The programs in `docs/spec/evidence/` are prototypes, not the implementation.

## Commands

Blood 0.0.28, a C compiler (Clang 16 or later on Linux) and Node.js 24:

```sh
blood toolchain install 0.0.28
blood check
blood lint
blood test
(umask 000 && blood test hemoterm.host)
tools/check-core.sh
python3 host/tests/terminal.py
python3 host/tests/loop.py
python3 host/tests/kill.py
node parity/gates.mjs
node parity/refused.mjs                     # programs that must not compile
node parity/run.mjs --kind golden
node parity/run.mjs --kind diff --cases 2000
node parity/run.mjs --kind diff --cases 2000 --target wasm
node parity/run.mjs --kind terminals --cases 2000
node parity/run.mjs --kind patch --cases 1000
node parity/run.mjs --kind session --cases 200
node parity/run.mjs --kind crash --cases 1000
node parity/mutants.mjs --changed origin/main   # planted bugs must be found
blood build hemoterm.web --target wasm32-unknown-unknown --emit cdylib --release -o hemoterm.wasm
node --test parity/*.test.mjs tools/fetch.test.mjs
node parity/wasm.mjs
node bench/bytes.mjs
node tools/workflow-lint.mjs
node tools/keys.mjs                         # docs/keys.md and docs/tools.md match the code
(cd docs/spec/evidence && blood test)       # the prototypes
```

Lean 4.37.0, only for `spec/`: `(cd spec && lake build && node check.mjs)`.

## Hard rules

1. The core (`tui`, `tx`, `session`, `agent`) keeps `caps: []`. A capability that it needs is a service that the caller provides.
2. A linear value for a staged edit or a running command is consumed on every path. Do not work around the compiler.
3. Something that must not compile gets a program in `parity/refused/`, with a twin that compiles.
4. No `sorry`, and no new axioms.
5. A theorem is about the model. There is no implementation that it says anything about yet.
6. Workspace files, command output and model output are untrusted. Assume that prompt injection succeeds.
7. Never skip a test or loosen a gate to get a green run. Workflow actions are pinned by commit hash.

## A pull request

One issue, one branch, `Closes #n`. Problem, solution, the commands that you ran with their results, caveats. A line in [CHANGELOG.md](CHANGELOG.md) if a reader would notice.

## Style

Short sentences, plain words, no dashes as punctuation. The name is always lowercase. Numbers carry their conditions, and no speed is claimed until it is measured. [branding/README.md](branding/README.md) has the rest.
