# Implementation Tracker: 2026-12-30

Generated from the spec corpus committed in [#1](https://github.com/AbdelStark/hemoterm/pull/1). Every implementable unit of work in the spec is filed below. Each issue is independently shippable once its dependencies are closed; cross-issue dependencies are noted inline.

110 implementation issues and 13 tracking issues. The status column shows the state when this file was generated. GitHub holds the current one.

**Priority.** p0: on the path to an acceptance criterion of a milestone. p1: needed for v0.1.0, with little depending on it. p2: can slip past v0.1.0. Most issues are p0 because the PRD's acceptance criteria name most of the system.

**Effort**, for one experienced contributor: s up to one day, m two to four days, l one to two weeks. The proofs of T1 and the integrations with sibling projects are the least certain estimates.

**Blocked** issues wait for a release of `hematome`, `bloodline`, `bloodtorch` or `sanguine`. Parts that can be done earlier are named in their notes.

## Milestone: M1: Lean spec and proofs

Lean model, proofs and golden files; workspace, base CI and gates. Exit: T1, T2 and T3 proved without `sorry`.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#2](https://github.com/AbdelStark/hemoterm/issues/2) | core: create the Blood workspace with pins and empty packages | ci | p0 | m | 0001 | - | open |
| [#3](https://github.com/AbdelStark/hemoterm/issues/3) | ci: run build and tests on Linux and macOS with a verified toolchain | ci | p0 | m | 0019, 0001 | #2 | open |
| [#4](https://github.com/AbdelStark/hemoterm/issues/4) | parity: implement the source gates | parity | p0 | m | 0001, 0015 | #2, #3 | open |
| [#5](https://github.com/AbdelStark/hemoterm/issues/5) | parity: build the harness for programs that must not compile | parity | p0 | m | 0015 | #2 | open |
| [#6](https://github.com/AbdelStark/hemoterm/issues/6) | docs: check links, anchors and open questions in CI | docs | p1 | s | 0019 | #3 | open |
| [#7](https://github.com/AbdelStark/hemoterm/issues/7) | docs: add contributor, security and changelog files | docs | p1 | s | 0019 | #6 | open |
| [#8](https://github.com/AbdelStark/hemoterm/issues/8) | docs: decide the license and add it | docs | p0 | s | 0001 | - | open |
| [#9](https://github.com/AbdelStark/hemoterm/issues/9) | spec: create the Lean package, its source check and CI job | spec | p0 | s | 0014, 0019 | #3 | open |
| [#10](https://github.com/AbdelStark/hemoterm/issues/10) | spec: add the width table and cluster width rule | spec | p0 | m | 0002, 0014 | #9 | open |
| [#11](https://github.com/AbdelStark/hemoterm/issues/11) | spec: model cells, grids and `put` | spec | p0 | m | 0002, 0014 | #10 | open |
| [#12](https://github.com/AbdelStark/hemoterm/issues/12) | spec: model terminal operations and prove the byte codec | spec | p0 | m | 0014, 0003 | #11 | open |
| [#13](https://github.com/AbdelStark/hemoterm/issues/13) | spec: model a terminal with an adversary | spec | p0 | m | 0014 | #12 | open |
| [#14](https://github.com/AbdelStark/hemoterm/issues/14) | spec: write the executable emitter | spec | p0 | m | 0003, 0014 | #13 | open |
| [#15](https://github.com/AbdelStark/hemoterm/issues/15) | spec: prove that rows are painted correctly | spec | p0 | l | 0014, 0003 | #14 | open |
| [#16](https://github.com/AbdelStark/hemoterm/issues/16) | spec: complete theorem T1 with erase, scroll and envelope | spec | p0 | l | 0014, 0003 | #15 | open |
| [#17](https://github.com/AbdelStark/hemoterm/issues/17) | spec: model patches and the commit decision, prove T2 | spec | p0 | m | 0014, 0007 | #9 | open |
| [#18](https://github.com/AbdelStark/hemoterm/issues/18) | spec: model the session tree and prove T3 | spec | p0 | m | 0014, 0008 | #9 | open |
| [#19](https://github.com/AbdelStark/hemoterm/issues/19) | spec: generate golden files and check Blood results | spec | p0 | m | 0014, 0015 | #10, #14, #17, #18 | open |
| [#20](https://github.com/AbdelStark/hemoterm/issues/20) | spec: audit axioms and guard against vacuous theorems | spec | p0 | s | 0014 | #16, #17, #18 | open |
| [#21](https://github.com/AbdelStark/hemoterm/issues/21) | parity: enforce separate changes of specification and code | parity | p1 | s | 0015 | #4 | open |
| [#22](https://github.com/AbdelStark/hemoterm/issues/22) | ci: build the release workflow and tag the first alpha | ci | p1 | m | 0019 | #3, #7, #8 | open |

## Milestone: M2: Differential TUI

Renderer, input, layout and the first native loop. Exit: byte parity on random frames, natively and on wasm32.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#23](https://github.com/AbdelStark/hemoterm/issues/23) | tui: implement cells, grids and text placement | tui | p0 | m | 0002 | #2 | open |
| [#24](https://github.com/AbdelStark/hemoterm/issues/24) | tui: compare the library width table with the specification | tui | p0 | s | 0002 | #10, #23 | open |
| [#25](https://github.com/AbdelStark/hemoterm/issues/25) | tui: implement the row emitter | tui | p0 | l | 0003 | #19, #23 | open |
| [#26](https://github.com/AbdelStark/hemoterm/issues/26) | tui: add frame envelope, repaint and scroll hints | tui | p0 | m | 0003 | #25 | open |
| [#27](https://github.com/AbdelStark/hemoterm/issues/27) | parity: compare emitter output on golden and random frames | parity | p0 | l | 0015 | #19, #26 | open |
| [#28](https://github.com/AbdelStark/hemoterm/issues/28) | parity: add the hostile reference terminal | parity | p0 | m | 0015, 0003 | #27 | open |
| [#29](https://github.com/AbdelStark/hemoterm/issues/29) | tui: survey how terminals advance after common scripts | tui | p2 | m | 0003 | #26 | open |
| [#30](https://github.com/AbdelStark/hemoterm/issues/30) | tui: implement the input decoder | tui | p0 | m | 0005 | #2 | open |
| [#31](https://github.com/AbdelStark/hemoterm/issues/31) | tui: add the keymap and the command parser | tui | p0 | s | 0005 | #30 | open |
| [#32](https://github.com/AbdelStark/hemoterm/issues/32) | tui: implement the prompt editor | tui | p0 | m | 0004, 0005 | #23, #30 | open |
| [#33](https://github.com/AbdelStark/hemoterm/issues/33) | tui: lay out the screen and the status bar | tui | p0 | m | 0004 | #23 | open |
| [#34](https://github.com/AbdelStark/hemoterm/issues/34) | tui: render and scroll the transcript with a line cache | tui | p0 | m | 0004 | #26, #33 | open |
| [#35](https://github.com/AbdelStark/hemoterm/issues/35) | tui: render streaming markdown | tui | p0 | l | 0004 | #34 | open |
| [#36](https://github.com/AbdelStark/hemoterm/issues/36) | tui: render tool cards and diffs | tui | p0 | m | 0004 | #34 | open |
| [#37](https://github.com/AbdelStark/hemoterm/issues/37) | tui: add file and command pickers | tui | p0 | m | 0004 | #31, #32 | open |
| [#38](https://github.com/AbdelStark/hemoterm/issues/38) | web: build an import-free wasm module in CI | site | p0 | m | 0017 | #3, #25 | open |
| [#39](https://github.com/AbdelStark/hemoterm/issues/39) | parity: run frame parity on wasm32 | parity | p0 | m | 0015 | #27, #38 | open |
| [#40](https://github.com/AbdelStark/hemoterm/issues/40) | host: open, query and restore the terminal | cli | p0 | m | 0016 | #2, #26 | open |
| [#41](https://github.com/AbdelStark/hemoterm/issues/41) | host: run the event loop with resize and a demo view | cli | p0 | m | 0016 | #30, #35, #40 | open |
| [#42](https://github.com/AbdelStark/hemoterm/issues/42) | bench: gate bytes per frame | bench | p0 | m | 0018 | #26, #35 | open |
| [#43](https://github.com/AbdelStark/hemoterm/issues/43) | parity: check that planted bugs are found | parity | p1 | m | 0015 | #28, #39 | open |
| [#44](https://github.com/AbdelStark/hemoterm/issues/44) | ci: run high-volume parity every night | ci | p1 | m | 0019, 0015 | #28, #39 | open |

## Milestone: M3: Linear edits, undo and sessions

Patches, commit, sessions and undo. Exit: misuse is refused by the compiler; undo, tree and fork pass random, crash and `bloodline` runs.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#45](https://github.com/AbdelStark/hemoterm/issues/45) | tx: implement workspace-relative paths | tx | p0 | s | 0009 | #2 | open |
| [#46](https://github.com/AbdelStark/hemoterm/issues/46) | tx: implement patches and their inverses | tx | p0 | m | 0007 | #45 | open |
| [#47](https://github.com/AbdelStark/hemoterm/issues/47) | tx: compute line diffs for display | tx | p0 | m | 0007, 0004 | #2 | open |
| [#48](https://github.com/AbdelStark/hemoterm/issues/48) | tx: add the file store service with memory and fault layers | tx | p0 | m | 0007, 0013 | #45 | open |
| [#49](https://github.com/AbdelStark/hemoterm/issues/49) | tx: implement the atomic commit | tx | p0 | m | 0007 | #46, #48 | open |
| [#50](https://github.com/AbdelStark/hemoterm/issues/50) | tx: add linear command handles and the process service | tx | p0 | m | 0009, 0013 | #2 | open |
| [#51](https://github.com/AbdelStark/hemoterm/issues/51) | session: write and read log lines with a hash chain | session | p0 | m | 0008 | #19, #46 | open |
| [#52](https://github.com/AbdelStark/hemoterm/issues/52) | session: implement the append-only tree | session | p0 | m | 0008 | #51 | open |
| [#53](https://github.com/AbdelStark/hemoterm/issues/53) | session: add the log service and logged patches | session | p0 | m | 0007, 0008 | #48, #52 | open |
| [#54](https://github.com/AbdelStark/hemoterm/issues/54) | session: recover open edits when a session opens | session | p0 | m | 0007, 0008 | #49, #53 | open |
| [#55](https://github.com/AbdelStark/hemoterm/issues/55) | session: implement undo | session | p0 | m | 0007 | #54 | open |
| [#56](https://github.com/AbdelStark/hemoterm/issues/56) | agent: declare the five services and the linear App | agent | p0 | m | 0006 | #33, #50, #53 | open |
| [#57](https://github.com/AbdelStark/hemoterm/issues/57) | parity: refuse misuse of patches, handles and the App | parity | p0 | s | 0015, 0007 | #5, #56 | open |
| [#58](https://github.com/AbdelStark/hemoterm/issues/58) | parity: compare patches and sessions with Lean | parity | p0 | m | 0015 | #39, #55 | open |
| [#59](https://github.com/AbdelStark/hemoterm/issues/59) | parity: add mutants for edits, sessions and undo | parity | p1 | s | 0015 | #43, #58, #61 | open |
| [#60](https://github.com/AbdelStark/hemoterm/issues/60) | session: add keyed pseudo-random decisions | session | p0 | s | 0013 | #53 | open |
| [#61](https://github.com/AbdelStark/hemoterm/issues/61) | parity: crash at every operation and check recovery | parity | p0 | m | 0007, 0013 | #55, #60 | open |
| [#62](https://github.com/AbdelStark/hemoterm/issues/62) | host: implement the native file store | cli | p0 | m | 0007, 0009 | #49, #54, #63 | open |
| [#63](https://github.com/AbdelStark/hemoterm/issues/63) | host: implement the native session log | cli | p0 | m | 0008, 0016 | #53 | open |
| [#64](https://github.com/AbdelStark/hemoterm/issues/64) | tui: show and navigate the session tree | tui | p0 | m | 0005, 0008 | #37, #52 | open |
| [#65](https://github.com/AbdelStark/hemoterm/issues/65) | cli: list, show and verify sessions | cli | p1 | m | 0016, 0008 | #63 | open |
| [#66](https://github.com/AbdelStark/hemoterm/issues/66) | session: sign checkpoints through sanguine | session | p2 | m | 0008 | #65 | blocked |
| [#67](https://github.com/AbdelStark/hemoterm/issues/67) | parity: run the commit protocol under bloodline | parity | p0 | l | 0013 | #61 | blocked |

## Milestone: M4: Tool loop and extensions

Agent loop, four tools, approval, providers, extensions and command line. Exit: end-to-end runs with scripts and a live provider; a guest is stopped at an undeclared call.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#68](https://github.com/AbdelStark/hemoterm/issues/68) | agent: add normalized model events and the scripted model | agent | p0 | m | 0011, 0013, 0008 | #56, #60 | open |
| [#69](https://github.com/AbdelStark/hemoterm/issues/69) | agent: implement the turn loop | agent | p0 | l | 0006, 0011 | #36, #37, #55, #64, #68, #71 | open |
| [#70](https://github.com/AbdelStark/hemoterm/issues/70) | agent: handle interrupt, timeout and retry | agent | p0 | m | 0006, 0011 | #69 | open |
| [#71](https://github.com/AbdelStark/hemoterm/issues/71) | agent: implement read, write and edit | agent | p0 | m | 0009 | #55, #56 | open |
| [#72](https://github.com/AbdelStark/hemoterm/issues/72) | agent: define tool schemas and the system prompt | agent | p0 | s | 0009, 0006 | #71 | open |
| [#73](https://github.com/AbdelStark/hemoterm/issues/73) | agent: implement the bash tool with a native process layer | agent | p0 | m | 0009, 0016 | #50, #71 | open |
| [#74](https://github.com/AbdelStark/hemoterm/issues/74) | host: list workspace files for the picker | cli | p1 | s | 0009 | #37, #62 | open |
| [#75](https://github.com/AbdelStark/hemoterm/issues/75) | agent: implement approval modes and the approval panel | agent | p0 | m | 0010, 0004 | #47, #69 | open |
| [#76](https://github.com/AbdelStark/hemoterm/issues/76) | agent: evaluate policy files | agent | p1 | m | 0010 | #75 | open |
| [#77](https://github.com/AbdelStark/hemoterm/issues/77) | agent: parse the messages wire format | agent | p0 | m | 0011 | #68 | open |
| [#78](https://github.com/AbdelStark/hemoterm/issues/78) | agent: parse the chat wire format | agent | p1 | m | 0011 | #77 | open |
| [#79](https://github.com/AbdelStark/hemoterm/issues/79) | host: stream model replies over HTTPS | cli | p0 | l | 0011 | #41, #77 | open |
| [#80](https://github.com/AbdelStark/hemoterm/issues/80) | agent: run local models through bloodtorch | agent | p1 | m | 0011 | #68 | blocked |
| [#81](https://github.com/AbdelStark/hemoterm/issues/81) | cli: load and validate the configuration | cli | p0 | m | 0016, 0011 | #2 | open |
| [#82](https://github.com/AbdelStark/hemoterm/issues/82) | cli: assemble the interactive command | cli | p0 | m | 0016, 0005 | #62, #70, #72, #73, #75, #79, #81, #89 | open |
| [#83](https://github.com/AbdelStark/hemoterm/issues/83) | cli: add the headless run command | cli | p1 | m | 0016, 0010 | #76, #81, #89 | open |
| [#84](https://github.com/AbdelStark/hemoterm/issues/84) | cli: report errors with codes and exit status | cli | p1 | s | 0016 | #82, #83 | open |
| [#85](https://github.com/AbdelStark/hemoterm/issues/85) | cli: write the diagnostic log | cli | p1 | m | 0016, 0006 | #82, #86 | open |
| [#86](https://github.com/AbdelStark/hemoterm/issues/86) | host: keep provider keys out of every output | cli | p0 | m | 0011, 0009 | #73, #79 | open |
| [#87](https://github.com/AbdelStark/hemoterm/issues/87) | parity: attack the controls listed in the security section | parity | p1 | m | 0010, 0009, 0002 | #76, #82 | open |
| [#88](https://github.com/AbdelStark/hemoterm/issues/88) | agent: check every layer against the service contracts | agent | p1 | m | 0006 | #82 | open |
| [#89](https://github.com/AbdelStark/hemoterm/issues/89) | agent: load scenarios and run them deterministically | agent | p0 | m | 0013 | #70, #75 | open |
| [#90](https://github.com/AbdelStark/hemoterm/issues/90) | agent: record runs and replay them | agent | p1 | m | 0013 | #82, #86, #89 | open |
| [#91](https://github.com/AbdelStark/hemoterm/issues/91) | ci: run scenarios end to end on every target | ci | p0 | m | 0013, 0019 | #39, #89 | open |
| [#92](https://github.com/AbdelStark/hemoterm/issues/92) | ext: parse and check extension manifests | ext | p0 | m | 0012 | #56 | open |
| [#93](https://github.com/AbdelStark/hemoterm/issues/93) | ext: stage extension writes in an overlay | ext | p0 | m | 0012 | #46, #48 | open |
| [#94](https://github.com/AbdelStark/hemoterm/issues/94) | ext: load, reload and unload with approval of new authority | ext | p0 | m | 0012 | #69, #92, #93 | open |
| [#95](https://github.com/AbdelStark/hemoterm/issues/95) | ext: run guests in hematome | ext | p0 | l | 0012 | #94 | blocked |
| [#96](https://github.com/AbdelStark/hemoterm/issues/96) | agent: test live providers by hand and record the result | agent | p1 | s | 0011 | #78, #82, #86 | open |

## Milestone: M5: Benchmarks, docs and playground

Browser module, site, documentation, measurements and release. Exit: the site deploys from CI and `v0.1.0` is tagged.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#97](https://github.com/AbdelStark/hemoterm/issues/97) | web: implement the module exports | site | p0 | m | 0017 | #38, #89 | open |
| [#98](https://github.com/AbdelStark/hemoterm/issues/98) | site: run the module in a worker | site | p0 | m | 0017 | #97 | open |
| [#99](https://github.com/AbdelStark/hemoterm/issues/99) | site: build the terminal page | site | p0 | l | 0017 | #31, #98, #100 | open |
| [#100](https://github.com/AbdelStark/hemoterm/issues/100) | site: parse and create share links | site | p0 | s | 0017 | #2 | open |
| [#101](https://github.com/AbdelStark/hemoterm/issues/101) | site: write the demo scenarios | site | p1 | m | 0017, 0013 | #89 | open |
| [#102](https://github.com/AbdelStark/hemoterm/issues/102) | site: reload an extension in the browser | site | p1 | m | 0017, 0012 | #95, #99, #101 | blocked |
| [#103](https://github.com/AbdelStark/hemoterm/issues/103) | site: make the playground accessible | site | p1 | m | 0017 | #99 | open |
| [#104](https://github.com/AbdelStark/hemoterm/issues/104) | site: build the landing page | site | p1 | m | 0017, 0018 | #99, #108 | open |
| [#105](https://github.com/AbdelStark/hemoterm/issues/105) | docs: build the documentation and write the user pages | docs | p1 | m | 0017 | #7, #82, #83 | open |
| [#106](https://github.com/AbdelStark/hemoterm/issues/106) | docs: write pages on layers, extensions and the Lean model | docs | p1 | m | 0017, 0014 | #16, #88, #105 | open |
| [#107](https://github.com/AbdelStark/hemoterm/issues/107) | site: test the site in three browsers | site | p0 | m | 0017 | #99, #100 | open |
| [#108](https://github.com/AbdelStark/hemoterm/issues/108) | bench: measure time and memory on both targets | bench | p1 | m | 0018 | #42, #69, #97 | open |
| [#109](https://github.com/AbdelStark/hemoterm/issues/109) | bench: compare results and warn about slower times | bench | p2 | s | 0018 | #108 | open |
| [#110](https://github.com/AbdelStark/hemoterm/issues/110) | ci: deploy the site after all gates | ci | p0 | m | 0019, 0017 | #20, #42, #58, #61, #91, #107 | open |
| [#111](https://github.com/AbdelStark/hemoterm/issues/111) | ci: release v0.1.0 | ci | p0 | m | 0019 | #22, #83, #84, #85, #87, #96, #101, #103, #104, #105, #106, #108, #110 | open |

## Tracking Issues

- [#112](https://github.com/AbdelStark/hemoterm/issues/112) [Tracking] Toolchain, CI and release (7 issues)
- [#113](https://github.com/AbdelStark/hemoterm/issues/113) [Tracking] Lean specification (12 issues)
- [#114](https://github.com/AbdelStark/hemoterm/issues/114) [Tracking] Parity and change isolation (13 issues)
- [#115](https://github.com/AbdelStark/hemoterm/issues/115) [Tracking] Terminal interface (14 issues)
- [#116](https://github.com/AbdelStark/hemoterm/issues/116) [Tracking] Edit transactions (6 issues)
- [#117](https://github.com/AbdelStark/hemoterm/issues/117) [Tracking] Sessions and undo (7 issues)
- [#118](https://github.com/AbdelStark/hemoterm/issues/118) [Tracking] Agent loop, tools and approval (11 issues)
- [#119](https://github.com/AbdelStark/hemoterm/issues/119) [Tracking] Model providers (5 issues)
- [#120](https://github.com/AbdelStark/hemoterm/issues/120) [Tracking] Sandboxed extensions (4 issues)
- [#121](https://github.com/AbdelStark/hemoterm/issues/121) [Tracking] Native host and command line (13 issues)
- [#122](https://github.com/AbdelStark/hemoterm/issues/122) [Tracking] Browser module and site (10 issues)
- [#123](https://github.com/AbdelStark/hemoterm/issues/123) [Tracking] Benchmarks (3 issues)
- [#124](https://github.com/AbdelStark/hemoterm/issues/124) [Tracking] Documentation and community files (5 issues)

## Cross-Cutting Dependencies

- [#2](https://github.com/AbdelStark/hemoterm/issues/2) blocks [#23](https://github.com/AbdelStark/hemoterm/issues/23) because every Blood package needs the workspace and its capability settings.
- [#14](https://github.com/AbdelStark/hemoterm/issues/14) blocks [#19](https://github.com/AbdelStark/hemoterm/issues/19) because golden files are produced by the emitter model.
- [#19](https://github.com/AbdelStark/hemoterm/issues/19) blocks [#25](https://github.com/AbdelStark/hemoterm/issues/25) because the Blood emitter is written against golden bytes.
- [#27](https://github.com/AbdelStark/hemoterm/issues/27) blocks [#39](https://github.com/AbdelStark/hemoterm/issues/39) because both targets feed the same checker.
- [#26](https://github.com/AbdelStark/hemoterm/issues/26) blocks [#40](https://github.com/AbdelStark/hemoterm/issues/40) because the host writes the frames the renderer produces.
- [#53](https://github.com/AbdelStark/hemoterm/issues/53) blocks [#56](https://github.com/AbdelStark/hemoterm/issues/56) because the services of the App use `LoggedPatch`.
- [#48](https://github.com/AbdelStark/hemoterm/issues/48) blocks [#93](https://github.com/AbdelStark/hemoterm/issues/93) because extension writes are staged on top of the store service.
- [#55](https://github.com/AbdelStark/hemoterm/issues/55) blocks [#61](https://github.com/AbdelStark/hemoterm/issues/61) because the crash test includes undo.
- [#61](https://github.com/AbdelStark/hemoterm/issues/61) blocks [#67](https://github.com/AbdelStark/hemoterm/issues/67) because the exhaustive test finds simple faults before the disk model is involved.
- [#47](https://github.com/AbdelStark/hemoterm/issues/47) blocks [#75](https://github.com/AbdelStark/hemoterm/issues/75) because approval shows the full diff.
- [#68](https://github.com/AbdelStark/hemoterm/issues/68) blocks [#69](https://github.com/AbdelStark/hemoterm/issues/69) because the loop is developed on the scripted model.
- [#89](https://github.com/AbdelStark/hemoterm/issues/89) blocks [#91](https://github.com/AbdelStark/hemoterm/issues/91) because scenarios are the end-to-end test cases.
- [#89](https://github.com/AbdelStark/hemoterm/issues/89) blocks [#97](https://github.com/AbdelStark/hemoterm/issues/97) because the browser runs scenarios only.
- [#95](https://github.com/AbdelStark/hemoterm/issues/95) blocks [#102](https://github.com/AbdelStark/hemoterm/issues/102) because the browser demonstration needs a real engine.
- [#107](https://github.com/AbdelStark/hemoterm/issues/107) blocks [#110](https://github.com/AbdelStark/hemoterm/issues/110) because nothing is published before the share links are tested.
- External: [#66](https://github.com/AbdelStark/hemoterm/issues/66) waits for `sanguine`, [#67](https://github.com/AbdelStark/hemoterm/issues/67) waits for `bloodline`, [#80](https://github.com/AbdelStark/hemoterm/issues/80) waits for `bloodtorch`, [#95](https://github.com/AbdelStark/hemoterm/issues/95) waits for `hematome`. M3 and M4 cannot close without `bloodline` and `hematome`.

## First issues to pick up

[#2](https://github.com/AbdelStark/hemoterm/issues/2), [#8](https://github.com/AbdelStark/hemoterm/issues/8) have no dependencies. After them: [#3](https://github.com/AbdelStark/hemoterm/issues/3), [#5](https://github.com/AbdelStark/hemoterm/issues/5), [#9](https://github.com/AbdelStark/hemoterm/issues/9), [#30](https://github.com/AbdelStark/hemoterm/issues/30), [#45](https://github.com/AbdelStark/hemoterm/issues/45), [#47](https://github.com/AbdelStark/hemoterm/issues/47), [#50](https://github.com/AbdelStark/hemoterm/issues/50), [#81](https://github.com/AbdelStark/hemoterm/issues/81), [#100](https://github.com/AbdelStark/hemoterm/issues/100).
