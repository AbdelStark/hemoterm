# RFC-0017: Browser build, playground and site

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M5

## Summary

`hemoterm.wasm` contains the core, the scripted layers and the extension host, and imports nothing. A Web Worker runs it. The page shows its output in an ordinary terminal emulator written in JavaScript. A share link names a scenario and a seed. The site is static and deploys from CI only after all gates pass.

## Motivation

PRD section 2 asks for a landing page, developer documentation and a live terminal that runs the real module in a Web Worker over an in-memory workspace, with `?scenario=<id>&seed=<u64>` links. FR9 ties publication to the gates. PRD section 6 names colliding browser chords as a risk.

## Goals

- The page runs the module that CI tested, not a rebuild.
- A link reproduces a run exactly.
- The module cannot reach the network, storage or the page, whatever it computes.

## Non-Goals

- Live model providers in the browser. This would put keys into a page.
- `bash` in the browser. Commands are scripted, and the page says so.
- An embeddable package.

## Proposed Design

### Module

```
blood build hemoterm.web --target wasm32-unknown-unknown --emit cdylib --release -o hemoterm.wasm
```

| Export | Purpose |
|---|---|
| `ht_abi() -> u32` | ABI version, 1 |
| `ht_open(scenario: [u8], seed: u64, rows: u32, cols: u32) -> u64` | Session handle, or 0 |
| `ht_input(h, bytes: [u8], now_ms: u64) -> u32` | Feed terminal input |
| `ht_tick(h, now_ms: u64) -> u32` | Advance; returns milliseconds until the next wanted tick, or `0xFFFFFFFF` |
| `ht_resize(h, rows: u32, cols: u32) -> u32` | Resize |
| `ht_take(h, mut out: [u8]) -> u64` | Copy pending frame bytes; returns the number still pending |
| `ht_ext(h, manifest: [u8], module: [u8]) -> u32` | Load or reload an extension |
| `ht_state(h, mut out: [u8]) -> u64` | JSON with head, branch, files and their digests, frame hash, chain |
| `ht_error(h, mut out: [u8]) -> u64` | Text of the last error |
| `ht_close(h)` | Free the session |

Sessions live in the standard library's keyed box store, whose handles are validated on use. The linear `App` is taken out for a call and put back afterwards.

- INV-WEB: the module's import section is empty.

The prototype linked the emitter, the markdown and the fuzzy package this way, without imports, at 218 KB after gzip.

### Worker and page

The page sends `open`, `input`, `resize`, `ext`, `pause`, `close`; the worker sends `ready`, `frame` (bytes), `state`, `failed`. The worker owns the clock. A worker that is silent for 5 seconds is terminated and restarted. A Blood trap ends the instance, and the page offers a restart with the same link.

The emulator is `@xterm/xterm`, pinned by version and hash and served from the site. It is a third implementation of terminal behaviour, next to the two in the parity suite.

Terminal input is the emulator's byte output, so the decoder of [RFC-0005](RFC-0005-input-and-commands.md) is used unchanged. Buttons for undo, tree, fork, interrupt, approve and deny send the same bytes as the keys. The page has a text log of the transcript for screen readers, updated from `ht_state` when a turn ends.

### Scenarios

| Id | Shows |
|---|---|
| `fix-typo` | Streaming, one edit with approval, `/undo` |
| `branches` | `/fork`, two branches, `/tree` |
| `wide-text` | CJK, emoji and combining marks while streaming |
| `denied-edit` | Denial and a stale edit |
| `ext-reload` | An extension loaded, edited and reloaded; a call without a grant is refused |
| `long-output` | Large scripted command output, collapsed cards, scrolling |

`ext-reload` offers two prebuilt modules from the site and accepts a module chosen by the visitor. A chosen file stays in the page and is not part of a link.

### Share links

`?scenario=<id>&seed=<u64>`. The id matches `[a-z0-9-]{1,32}` and must exist. The seed is decimal without leading zeros and is parsed as a BigInt. Missing parameters mean `fix-typo` and 0. Repeated, unknown or malformed parameters show an error and start nothing. The visitor's own typing is not part of a link.

### Site

The site is plain HTML, CSS and ES modules, with documentation generated from Markdown by a script in `site/`. It has no framework, analytics or third-party requests. A content security policy in a `meta` element allows `'self'` and `'wasm-unsafe-eval'` only.

Documentation pages: getting started; keys and commands; services and layers; writing an extension; local models; session format; the Lean model and its limits; security. The landing page shows the terminal, the four tools, which theorems are proved and what they do not cover, and the benchmark numbers of the deployed commit.

Pages meet WCAG 2.2 AA contrast, work with the keyboard and respect reduced motion. The terminal does not trap Tab: Esc followed by Tab leaves it.

### Interim site

Until M5 a smaller site is published. It has a landing page, guides, and every page of the specification and the RFCs. `site/build.mjs` renders them with a small renderer of its own and no dependency, and it fails on a broken link. It writes to `site/dist`. The front page runs the renderer prototype of `docs/spec/evidence` and says so. There is no agent, no scenario and no share link. The site is published after the jobs that exist. The design here replaces it.

### Deployment

The deploy job runs on the default branch after every required job of [RFC-0019](RFC-0019-ci-and-release.md#jobs). It uses the tested artifact. The footer shows the commit and the module's SHA-256.

### Failure modes

| Failure | Response |
|---|---|
| No WebAssembly or worker | The documentation works; the terminal area shows a message and a recorded frame as text |
| Bad link | An error naming the parameter |
| Extension file over 4 MiB | Refused before it reaches the worker |

## Alternatives Considered

- **A canvas renderer of our own.** Matches the PRD's wording "browser terminal canvases". Rejected: fonts, selection, input methods and accessibility are already solved in the emulator.
- **Send cell grids instead of ANSI bytes.** Faster. Rejected: the page should demonstrate the real output path.
- **Host imports for time and output.** Rejected: an empty import section is a stronger and simpler property.

## Drawbacks

- The emulator is a runtime dependency of the site and adds to the page weight.
- The browser shows scripted model replies, which some visitors may take for a live model. The page labels them.

## Migration / Rollout

The import-free build is proven in M2 for the parity suite. The page arrives in M5.

## Testing Strategy

- Import section empty and size within budget on every build.
- A headless browser opens each scenario link and compares frame hash and chain with the native run.
- Link parser table: missing, repeated, negative, hexadecimal, 2^64, leading zero, unknown id.
- Every button and every key of the keymap works in Chromium, Firefox and WebKit.
- Automated accessibility checks on each page; one keyboard and one screen reader walkthrough per release, recorded in the release checklist.

## Open Questions

None.

## References

- PRD section 2 (`site`), FR9, M5, section 6.
- [Prototype](../spec/evidence/README.md).
