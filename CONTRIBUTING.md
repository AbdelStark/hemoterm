# Contributing

Pick an open issue. Work on a branch and open one pull request for that issue. Name the issue in the description with `Closes #n`.

## Run the gates

CI runs these commands on Linux x86-64 and macOS arm64. They need Blood 0.0.28, a C compiler, and Node.js 24.

```sh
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

Install the pinned compiler with `blood toolchain install 0.0.28`, or with `tools/install-blood.sh` as CI does. The download is checked against `tools/downloads.sha256`.

## Add a refused program

Put the program in `parity/refused/<case>.blood`. The first two lines name the compiler code and the refused definition:

```blood
// expect: service_wiring
// at: ambient_stdout
```

Add a twin `parity/refused/<case>.ok.blood` that fixes the mistake and compiles. The harness builds a temporary workspace that depends on the core, runs `blood --json check --all-errors`, and requires that code and name. Run `node parity/refused.mjs`.
