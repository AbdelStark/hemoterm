<p align="center">
  <a href="https://abdelstark.github.io/hemoterm/">
    <img src="branding/social/card.png" alt="hemoterm. Only the cells that changed. Pre-alpha." width="840">
  </a>
</p>

<h1 align="center">hemoterm</h1>

<p align="center">
  <strong>A small coding agent for the terminal, designed in the open before it is built. In Blood, with proofs.</strong>
</p>

<p align="center">
  <a href="https://github.com/AbdelStark/hemoterm/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/AbdelStark/hemoterm/ci.yml?branch=main&label=CI&style=for-the-badge&labelColor=090909" alt="CI status of main"></a>
  <a href="#status"><img src="https://img.shields.io/badge/status-pre--alpha-C20F25?style=for-the-badge&labelColor=090909" alt="Status: pre-alpha"></a>
  <a href="https://github.com/anomalyco/blood/releases"><img src="https://img.shields.io/badge/Blood-0.0.28-1C7A4F?style=for-the-badge&labelColor=090909" alt="Blood 0.0.28"></a>
  <a href="spec/"><img src="https://img.shields.io/badge/Lean-4.37.0-1C7A4F?style=for-the-badge&labelColor=090909" alt="Lean 4.37.0"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0-1C7A4F?style=for-the-badge&labelColor=090909" alt="License: Apache-2.0"></a>
</p>

<p align="center">
  <a href="#status"><strong>What exists</strong></a> &middot;
  <a href="#quick-start"><strong>Try it</strong></a> &middot;
  <a href="#the-design"><strong>Design</strong></a> &middot;
  <a href="SPEC.md"><strong>Spec</strong></a> &middot;
  <a href="https://abdelstark.github.io/hemoterm/"><strong>Website</strong></a> &middot;
  <a href="CONTRIBUTING.md"><strong>Contributing</strong></a> &middot;
  <a href="SECURITY.md"><strong>Security</strong></a>
</p>

A coding agent edits your files and runs commands on your machine. The parts that must not go wrong are few: which bytes reach the terminal, whether an edit lands whole or not at all, whether history survives, what an extension may touch. hemoterm puts those parts into types and proofs, and keeps everything else ordinary.

> [!IMPORTANT]
> **There is no agent to run yet.** What exists is the specification, a Lean 4 model of the renderer with its first proofs, and prototypes. The Blood packages hold the parts, but no command puts them together. If you want to use a coding agent today, this is not it. If you want to help build one, or argue with the design, you are early.

The first piece that moves is the renderer. It compares two grids of cells and sends only the difference. [It runs on the website](https://abdelstark.github.io/hemoterm/#chamber), where the cells that changed light up and the bytes are printed beside them.

## Quick start

You need [Blood](https://github.com/anomalyco/blood) and a C compiler (Clang 16 or later on Linux), on Linux or an Apple Silicon Mac.

```sh
git clone https://github.com/AbdelStark/hemoterm && cd hemoterm
blood toolchain install 0.0.28
(cd docs/spec/evidence && blood test)
```

The prototype of the renderer draws 300 random sequences of 12 frames, with wide characters, emoji and combining marks, into a terminal emulator, and the grids have to be equal each time.

With Node.js 24, you can also watch the compiler say no:

```sh
node parity/refused.mjs
```

```text
refused: 2 cases
```

Both are programs in which the core tries to reach the outside world. This is one of them, whole:

```blood
namespace refused

pub fn ambient_stdout() { provide { std.sys.SystemStdio } { std.sys.Stdio.eprintln("x") } }
```

```text
rejected service_wiring: cannot provide `std.sys.SystemStdio`: package does not declare capability `.Stdio`
```

## The design

The agent does not run yet. It is [specified](SPEC.md), in 19 RFCs that you can disagree with.

- **Four tools:** read, write, edit, bash. The agent asks before it acts, unless you say otherwise.
- **An edit you cannot forget.** A staged edit is a linear value, so code that neither applies nor drops it does not compile. Every applied edit carries its inverse, and undo restores the exact bytes.
- **Sessions are a tree.** Go back, take another branch, keep both.
- **Extensions run in a sandbox** and get what their manifest declares: [hematome](https://github.com/AbdelStark/hematome), a sibling project.
- **The core is closed.** It declares the effects it uses, and the compiler refuses the rest.

What it will not do: `bash` runs with your rights once you approve it. hemoterm does not isolate it, and a command cannot be undone. [The security section](docs/spec/06-security.md) assumes that prompt injection succeeds, and goes from there.

## Status

| Exists | Not built yet |
|---|---|
| Specification: architecture, security and 19 RFCs | |
| Lean model of widths, grids, terminal output, the renderer, patches and the session tree | Extensions, and a command that uses the [model providers](docs/providers.md) |
| Proof that the rows that are painted equal the next grid, in the model | The interactive command |
| Packages for the interface, for edits with undo, and for sessions, compared with the model on random cases | A release |
| The agent loop with the four tools. It runs in tests only, with a scripted model and simulated commands. The [approval modes and policy files](docs/approval.md) are part of it | |
| Crash tests: a process is killed while it changes files, and the next start repairs them | |
| Checks for programs that must not compile | |

The proofs are about the model. They say nothing about the code, which is only tested against it. The [implementation tracker](docs/roadmap/IMPLEMENTATION.md) has the order of the work, and the [issues](https://github.com/AbdelStark/hemoterm/issues) are newer than this table.

## Sessions

A session is one file of JSON lines, linked by a hash chain. The [format](docs/session-format.md) is documented, so that you can read it without hemoterm. The agent that writes sessions does not exist yet, but the commands that read them do:

```sh
blood build hemoterm.cli.main -o hemoterm
./hemoterm session list              # the sessions of the current directory
./hemoterm session show ID           # the active branch as text, or as records with --json
./hemoterm session verify FILE       # exits with 5 and names the line if the chain is broken
```

Files are below `~/.local/state/hemoterm/sessions`, or `$XDG_STATE_HOME`. Only you can read them. They hold source code and command output in clear text, so look before you share one. The chain finds accidents, not forgery: whoever can write the file can compute it again.

## Repository layout

| Directory | Contents |
|---|---|
| `docs/` | Specification, RFCs, roadmap, and the prototypes in `docs/spec/evidence/` |
| `spec/` | Lean 4 model and proofs |
| `parity/` | Golden and random frame comparison, the hostile terminal, programs that must not compile, and the repository gates |
| `tui/`, `tx/`, `session/`, `agent/` | Core packages: interface, edits, sessions, agent |
| `host/`, `cli/`, `web/` | Adapters, command, and browser build |
| `bench/` | Frame byte workloads, result files, and hard budgets |
| `tools/` | Pinned downloads and checks |
| `site/` | Website |

## Development

```sh
blood check && blood lint && blood test
node parity/gates.mjs
```

The model needs [Lean](https://github.com/leanprover/elan): `cd spec && lake build && node check.mjs`. [CONTRIBUTING.md](CONTRIBUTING.md) lists every gate, and [AGENTS.md](AGENTS.md) is the short version for coding agents. [CHANGELOG.md](CHANGELOG.md) says what changed. Report vulnerabilities as [SECURITY.md](SECURITY.md) describes.

## Citation

To cite hemoterm, use the "Cite this repository" button on GitHub, or [CITATION.cff](CITATION.cff). There is no release yet, so name the commit that you used.

## License

[Apache License 2.0](LICENSE). [NOTICE](NOTICE) lists the third-party material.

## The other four

hemoterm is one of five experiments in the same language, each with a Lean model beside the code: [sanguine](https://github.com/AbdelStark/sanguine) (post-quantum cryptography), [bloodline](https://github.com/AbdelStark/bloodline) (simulation testing for distributed protocols), [bloodtorch](https://github.com/AbdelStark/bloodtorch) (neural-network inference), [hematome](https://github.com/AbdelStark/hematome) (a WebAssembly sandbox). Their [shared site](https://abdelstark.github.io/blood-arc/) shows them side by side.
