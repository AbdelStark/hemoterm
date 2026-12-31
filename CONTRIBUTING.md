# Contributing

Pick an open issue. Work on a branch and open one pull request for that issue. Name the issue in the description with `Closes #n`.

A change that a reader or a user would notice adds a line to [CHANGELOG.md](CHANGELOG.md). Report vulnerabilities as [SECURITY.md](SECURITY.md) describes, not in a pull request. The [code of conduct](CODE_OF_CONDUCT.md) applies everywhere in the project.

## Setup

You need Blood 0.0.28, Lean 4.37.0, a C compiler, and Node.js 24.

Install the pinned compiler with `blood toolchain install 0.0.28`, or with `tools/install-blood.sh` as CI does. Install Lean with elan or `tools/install-lean.sh`. Both downloads are checked against `tools/downloads.sha256`.

## Wasm toolchain

`hemoterm.wasm` is linked with Clang and `wasm-ld` of the same LLVM major. Both need the wasm32 backend. Apple Clang does not have it.

On Linux, CI installs `clang-18` and `lld-18`:

```sh
sudo apt-get install -qy --no-install-recommends clang-18 lld-18
export BLOOD_CC=/usr/bin/clang-18
export BLOOD_WASM_LD=/usr/bin/wasm-ld-18
```

On macOS, install Homebrew LLVM and LLD, then point the same variables at those binaries:

```sh
brew install llvm lld
export BLOOD_CC="$(brew --prefix llvm)/bin/clang"
export BLOOD_WASM_LD="$(brew --prefix lld)/bin/wasm-ld"
```

Build and check the module from the repository root:

```sh
blood build hemoterm.web --target wasm32-unknown-unknown --emit cdylib --release -o hemoterm.wasm
node parity/wasm.mjs
```

The gate fails if the import section is not empty, if the module does not instantiate with an empty import object, or if `gzip -9` exceeds `bench/budgets.json`.

## Run the gates

CI runs these commands from the repository root.

```sh
(cd spec && lake build)
node --test --test-concurrency=1 spec/*.test.mjs
node spec/check.mjs spec
node spec/audit.mjs
(cd spec && lake exe hemoterm-spec golden --out /tmp/golden)
diff -r /tmp/golden parity/golden
blood check
blood lint
blood test
(umask 000 && blood test hemoterm.host)   # modes of new files, also with 077
tools/check-core.sh
python3 host/tests/terminal.py
python3 host/tests/loop.py
python3 host/tests/kill.py                  # SIGKILL during changes, and a full disk on macOS
node --test tools/fetch.test.mjs
node --test parity/gates.test.mjs parity/isolation.test.mjs parity/refused.test.mjs tools/release.test.mjs
node --test parity/run.test.mjs parity/mutants.test.mjs parity/nightly.test.mjs
node parity/gates.mjs
node parity/refused.mjs
node parity/isolation.mjs
node parity/run.mjs --kind golden
node parity/run.mjs --kind diff --cases 2000
node parity/run.mjs --kind golden --target wasm
node parity/run.mjs --kind diff --cases 2000 --target wasm
node parity/run.mjs --kind terminals --cases 2000
node parity/run.mjs --kind patch --cases 1000
node parity/run.mjs --kind patch --cases 1000 --target wasm
node parity/run.mjs --kind session --cases 200
node parity/run.mjs --kind session --cases 200 --target wasm
node parity/run.mjs --kind crash --cases 1000
node parity/mutants.mjs --changed origin/main
node tools/workflow-lint.mjs
node --test docs/check.test.mjs tools/check-license.test.mjs
node docs/check.mjs
node tools/keys.mjs
node tools/check-license.mjs
node tools/release.mjs --dry-run --out /tmp/hemoterm-release
blood build hemoterm.web --target wasm32-unknown-unknown --emit cdylib --release -o hemoterm.wasm
node --test parity/wasm.test.mjs
node parity/wasm.mjs
node --test bench/bytes.test.mjs
blood run --release bench -- --json --out /tmp/hemoterm-bench.json
node bench/bytes.mjs --in /tmp/hemoterm-bench.json
```

## Change isolation

A pull request may change the specification or the implementation, not both. Oracle paths are `spec/`, `parity/golden/`, `parity/vectors/` and `docs/rfcs/`. Implementation paths are `tui/`, `tx/`, `session/`, `agent/`, `ext/`, `web/` and `host/`.

A change of behaviour takes two steps: first the specification with new golden files, then the implementation. Between the two, the affected golden cases are listed in `parity/pending.txt`. That file must be empty for a release.

A pull request that must touch both kinds of path needs the `spec-change` label and must name the RFC sentence it changes. CI runs `node parity/isolation.mjs` on pull requests. [RFC-0015](docs/rfcs/RFC-0015-parity-and-change-isolation.md#change-isolation) has the rule.

## RFC changes

A decision recorded in an RFC changes by editing the RFC in the same or an earlier pull request. A replaced RFC gets the status "Superseded by". An upgrade of Blood, Lean or a sibling project is a pull request of its own.

## Add a refused program

Put the program in `parity/refused/<case>.blood`. The first two lines name the compiler code and the refused definition:

```blood
// expect: service_wiring
// at: ambient_stdout
```

Add a twin `parity/refused/<case>.ok.blood` that fixes the mistake and compiles. The harness builds a temporary workspace that depends on the core, runs `blood --json check --all-errors`, and requires that code and name. Run `node parity/refused.mjs`.

## Add a mutant

A mutant is a patch in `parity/mutants/` that plants one bug. CI fails if no gate finds it. [parity/README.md](parity/README.md#mutants) has the steps.

## Read a nightly failure

The `nightly` workflow compares 200,000 random frames per target with Lean and with both terminals, compares 50,000 patches and 5,000 sessions per target with Lean, runs 10,000 sequences of changes with crashes and errors, and runs every mutant. On a failure it opens the issue "Nightly parity failed", or adds a comment if that issue is open. Each entry names the commit and the command:

```sh
git checkout COMMIT
node parity/run.mjs --kind diff --cases 10000 --seed SEED --target native
```

The seed gives the same cases on every machine. Add the failing case to a test before you fix the bug. Close the issue when the fix is on `main`.

To run it by hand, use `gh workflow run nightly.yml`. With `-f plant=true` it plants a wrong byte, which shows that a failure is reported.

## Release

Milestones are tagged `v0.1.0-alpha.1` to `v0.1.0-alpha.4`, then `v0.1.0`. A version pull request moves the changelog entries to that version and sets `VERSION`. `parity/pending.txt` must be empty. From M2, the nightly set must pass on the merge commit. A maintainer then pushes the tag.

The release job runs after every required job. It checks `LICENSE`, `parity/pending.txt` and the changelog, builds the specification archive, writes `SHA256SUMS`, and publishes a pre-release with provenance attestations. At M1 there is no command-line binary. Later milestones add the CLI and `hemoterm.wasm`.

A dry run builds the same files and does not publish:

```sh
node tools/release.mjs --dry-run --out /tmp/hemoterm-release
```

CI can also run the dry run with the `dry_run` workflow dispatch. [RFC-0019](docs/rfcs/RFC-0019-ci-and-release.md#release) has the steps.

## License

Contributions are accepted under the [Apache License 2.0](LICENSE), the license of the project.
