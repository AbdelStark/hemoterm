# Contributing

Pick an open issue. Work on a branch and open one pull request for that issue. Name the issue in the description with `Closes #n`.

A change that a reader or a user would notice adds a line to [CHANGELOG.md](CHANGELOG.md). Report vulnerabilities as [SECURITY.md](SECURITY.md) describes, not in a pull request. The [code of conduct](CODE_OF_CONDUCT.md) applies everywhere in the project.

## Setup

You need Blood 0.0.28, Lean 4.37.0, a C compiler, and Node.js 24.

Install the pinned compiler with `blood toolchain install 0.0.28`, or with `tools/install-blood.sh` as CI does. Install Lean with elan or `tools/install-lean.sh`. Both downloads are checked against `tools/downloads.sha256`.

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
tools/check-core.sh
node --test tools/fetch.test.mjs
node --test parity/*.test.mjs
node parity/gates.mjs
node parity/refused.mjs
node parity/isolation.mjs
node tools/workflow-lint.mjs
node --test docs/check.test.mjs tools/check-license.test.mjs
node docs/check.mjs
node tools/check-license.mjs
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

## License

Contributions are accepted under the [Apache License 2.0](LICENSE), the license of the project.
