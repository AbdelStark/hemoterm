# Contributing

Pick an open issue. Work on a branch and open one pull request for that issue. Name the issue in the description with `Closes #n`.

A change that a reader or a user would notice adds a line to [CHANGELOG.md](CHANGELOG.md). Report vulnerabilities as [SECURITY.md](SECURITY.md) describes, not in a pull request. The [code of conduct](CODE_OF_CONDUCT.md) applies everywhere in the project.

## Run the gates

CI runs these commands. They need Blood 0.0.28, Lean 4.37.0, a C compiler, and Node.js 24.

```sh
cd spec && lake build && node check.mjs && cd ..
node --test spec/*.test.mjs
blood check
blood lint
blood test
tools/check-core.sh
node --test tools/fetch.test.mjs
node --test parity/*.test.mjs
node parity/gates.mjs
node parity/refused.mjs
node tools/workflow-lint.mjs
```

Install the pinned compiler with `blood toolchain install 0.0.28`, or with `tools/install-blood.sh` as CI does. Install Lean with elan or `tools/install-lean.sh`. Both downloads are checked against `tools/downloads.sha256`.

## Add a refused program

Put the program in `parity/refused/<case>.blood`. The first two lines name the compiler code and the refused definition:

```blood
// expect: service_wiring
// at: ambient_stdout
```

Add a twin `parity/refused/<case>.ok.blood` that fixes the mistake and compiles. The harness builds a temporary workspace that depends on the core, runs `blood --json check --all-errors`, and requires that code and name. Run `node parity/refused.mjs`.

## License

Contributions are accepted under the [Apache License 2.0](LICENSE), the license of the project.
