# RFC-0019: CI gates and release

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M1 onward

## Summary

One workflow runs every gate. Merging, deployment and release depend on the same jobs. Milestones are tagged as pre-releases, and `v0.1.0` follows M5.

## Motivation

FR9 allows publication "only after proof, render-parity, undo, and wasm32-unknown-unknown gates pass". The pinned compiler is pre-alpha, so each guarantee needs a check that runs on every change.

## Goals

- No path to the site or a release skips a gate.
- A contributor can run each gate locally with one command.

## Non-Goals

- Windows, package registries, nightly builds for users.

## Proposed Design

### Jobs

| Job | Machines | Content | From |
|---|---|---|---|
| `spec` | Linux | `lake build`, axiom audit, source check, golden files unchanged | M1 |
| `build-test` | Linux x86-64, macOS arm64 | `blood check`, `blood lint`, `blood test`, core without sibling packages | M1 |
| `gates` | Linux | Source gates, refused programs, isolation, workflow lint | M1 |
| `docs` | Linux | Links and anchors in `docs/`, OPEN QUESTION format | M1 |
| `wasm` | Linux | Module build, empty import section, size | M2 |
| `parity` | Linux, macOS | [RFC-0015](RFC-0015-parity-and-change-isolation.md#comparisons), mutants | M2 |
| `bytes` | Linux | Byte budgets of RFC-0018 | M2 |
| `undo` | Linux, macOS | Exhaustive crash test, SIGKILL test, 1,000 fault seeds | M3 |
| `e2e` | Linux, macOS | Scenarios, terminal restoration, provider loopback tests | M4 |
| `site` | Linux | Site build, browser tests, accessibility | M5 |
| `bench` | Linux | RFC-0018; warns only | M5 |
| `deploy` | Linux | Publishes the site from the default branch after all of the above except `bench` | M5 |
| `nightly` | Linux, macOS | High-volume parity and fault runs | M2 |

A job is required from the day it exists. A nightly failure opens an issue with the command that reproduces it.

### Permissions and supply chain

Workflows have `contents: read` by default. Only `deploy` has `pages: write`. Only `deploy` and `release` have `id-token: write`. `release` also has `contents: write` and `attestations: write`. Actions are pinned by commit hash. The Blood archive and the Lean toolchain are checked against SHA-256 values in the repository. Pull requests from forks get no secrets, and `pull_request_target` is not used. CI never calls a live model.

### Release

1. A pull request moves entries from "Unreleased" in `CHANGELOG.md` to the version and updates the manifests. `parity/pending.txt` is empty.
2. The nightly set passes on the merge commit. Nightly starts at M2. Before that, the jobs that exist must pass on the merge commit.
3. A maintainer pushes the tag.
4. CI builds the artifacts for that milestone and publishes them with `SHA256SUMS` and provenance attestations. At M1 the artifact is the specification archive. From the first CLI build, CI also builds the CLI for Linux x86-64, Linux arm64 and macOS arm64 and `hemoterm.wasm`.
5. A dry run of the same job builds the files and does not publish.

| Milestone | Tag |
|---|---|
| M1 to M4 | `v0.1.0-alpha.1` to `v0.1.0-alpha.4` |
| M5 | `v0.1.0` |

### Failure modes

| Failure | Response |
|---|---|
| The pinned compiler archive disappears | CI uses its cache; the project moves to an available version in a dedicated pull request |
| A flaky job | Treated as a defect. Only downloads are retried |
| Deployment fails | The previous site stays |

## Alternatives Considered

- **Deploy the site on every push with a warning banner.** Rejected by FR9.
- **Run the nightly volume on each pull request.** Rejected: it is one hundred times the pull-request volume, and most review cycles gain nothing from it.
- **Separate workflows per area.** Rejected: `deploy` could then not depend on all of them directly.

## Drawbacks

- Pull requests wait for macOS runners.
- Pins need manual care.

## Migration / Rollout

The first four jobs come with the first code. Others are added with the parts they test.

## Testing Strategy

- One pull request per job with a deliberate failure, to see that merging is blocked and nothing deploys.
- A dry run of the release job before `v0.1.0-alpha.1`.

## Open Questions

None.

## References

- FR9, M5, PRD section 6.
