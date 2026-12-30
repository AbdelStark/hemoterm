PRD: hemoterm — Effect-Typed Agent Harness & Differential TUI in Blood (v0.1)



Status: Draft (v0.1 MVP)
Language: Blood (pure Blood core, zero std.Unsafe) + Lean 4 (executable cell-diff, tree-session & undo specs)
Targets: Native host PTY and freestanding wasm32-unknown-unknown (streaming ANSI diffs into a browser terminal)

1. Problem & Goal

Modern coding-agent harnesses (in the spirit of Pi and OpenCode) win developers over with fast keyboard-driven terminal UIs, minimal built-in tool loops, branching sessions, and hot-reloadable extensions. In existing runtimes, however, extensions run with ambient host privileges, aborted edits can leave partial workspace state, and flicker-free rendering bugs or multi-turn retry loops are hard to reproduce deterministically.
Goal: Build hemoterm, a keyboard-first terminal UI and minimal coding-agent harness written in pure Blood. Its core ships four built-in tools (read, write, edit, bash), a retained cell-grid ANSI/VT diff renderer, branching append-only sessions with transactional /undo, and capability-sandboxed extensions hosted on hematome. Pair the app with a Lean 4 formal spec in spec/ proving cell-diff soundness and undo reversibility, a reproducible render and loop benchmark suite, and a GitHub Pages site deployed via CI featuring developer docs and a live browser terminal running the real hemoterm.wasm binary. Because Blood is pre-alpha, v0.1 targets fast terminal UX, verifiable state transitions, and deterministic replay, not a native desktop GUI toolkit.

2. Scope


In Scope (v0.1 MVP)

• Differential cell-grid TUI (tui): Retained double-buffered terminal grid supporting synchronized output, minimal cursor/style ANSI diff emission, streaming markdown/code blocks, collapsible tool-call cards, inline unified diffs, status bar (model, token count, active branch, sandbox fuel), and fuzzy @file / /command pickers.
• Minimal 4-tool agent loop (agent): Clean turn loop exposing read, write, edit (exact-match search/replace with conflict rejection), and bash, plus slash commands (/tree, /fork, /undo, /model, /ext, /replay).
• Effect-based runtime boundary (LlmStream, ToolExec, SessionLog, Approval, Render):
	• LlmStream effect supporting remote HTTP streaming providers, a local bloodtorch model backend, and deterministic script replay (LlmReplay) for CI and browser demos.
	• ToolExec effect routing built-in tools through workspace-scoped policies and hot-reloadable .wasm extensions through hematome with explicit capability grants and fuel limits.
	• SessionLog effect storing sessions as an append-only tree of nodes (enabling /tree navigation and /fork without mutating prior branches), with optional checkpoint signing via sanguine.
	• Approval effect driving interactive inline diff confirmation, auto-approve mode, or non-interactive CI policy handlers.
	• Render effect emitting minimal ANSI/VT byte slices to either a native PTY or the browser terminal bridge.
• Linear edit & PTY transactions (tx): Linear PendingPatch and ChildHandle values ensuring every interrupted tool call or rejected diff either commits alongside its recorded inverse patch or rolls back cleanly without partial writes or leaked child handles.
• Lean 4 formal spec & agentic guardrails (spec/): Executable Lean 4 models of the double-buffered cell-diff renderer, append-only session tree, and PendingPatch apply/undo transitions; proved cell-diff equivalence, tree parent-preservation, and undo round-trip invariants with zero sorry; golden ANSI trace emission; and differential fuzzing against Blood.
• Performance benchmarks (bench/): Reproducible frame-diff latency (us/frame, median & p95), emitted ANSI bytes per streaming token delta, peak cell-grid and session-tree memory, keystroke-to-frame latency, and gzipped hemoterm.wasm bundle size exported as versioned JSON snapshots.
• Landing page, dev docs & live browser terminal playground (site/): Static site built and deployed to GitHub Pages via CI containing:
	• A landing page showcasing the terminal UI, minimal 4-tool architecture, proof status, and latest CI frame-diff benchmarks.
	• Developer docs covering keybindings, slash commands, effect handlers (LlmStream, ToolExec, SessionLog, Approval, Render), authoring sandboxed .wasm extensions for hematome, local bloodtorch wiring, and Lean 4 invariants.
	• An interactive browser terminal running compiled hemoterm.wasm inside a Web Worker over a virtual in-memory workspace, supporting live keyboard navigation, streaming demo sessions (LlmReplay), inline diff approval, /undo, /tree branching, live extension hot-reload inside hematome, and shareable ?scenario=<id>&seed=<u64> replay URLs.

Out of Scope (v0.1)

• Native macOS/Linux/Windows GPU windowing, custom font shaping, and image protocol rendering — v0.1 targets ANSI/VT terminals and browser terminal canvases.
• Multi-agent background swarms and remote collaborative session sync — deferred to v0.2.
• Unrestricted in-process host-language plugins (extensions run inside hematome Wasm sandboxes).

3. Functional Requirements

1. Minimal ANSI diff rendering: Given prev and next cell grids of equal dimensions, tui must emit ANSI/VT sequences that reconstruct next from prev without full-screen clears on incremental token updates or resize-free cursor moves.
2. Effect purity: The TUI layout engine, session tree, diff engine, and agent turn loop must declare their exact effects (/ {LlmStream, ToolExec, SessionLog, Approval, Render} or subset); no ambient stdout writes, filesystem calls, or global session state are permitted in the pure core.
3. Linear patch & process hygiene: Every staged file edit (PendingPatch) and spawned command handle (ChildHandle) must be linear so cancellation, timeout, or approval denial forces explicit rollback/reaping verified by negative compile tests.
4. Tree-structured sessions & reversible /undo: Appending a turn or forking from an earlier message must never overwrite existing branch history, and /undo on a committed edit or write must restore the exact pre-tool byte contents when no external modification conflicts.
5. Sandboxed hot-reloadable extensions: Extensions loaded via /ext must execute inside hematome with explicit per-extension capability manifests (Net, Fs, Clock, Secret, Fuel) so agent-authored extensions cannot access ungranted host resources.
6. Zero-unsafe core: Cell-grid diffing, markdown layout, fuzzy search, diff generation/application, session trees, and agent orchestration must compile cleanly without std.Unsafe or C FFI bindings (thin PTY raw-mode/termios shims stay isolated in the native CLI adapter).
7. Lean 4 proof & differential parity: spec/ must build cleanly via lake build with zero sorry placeholders and prove:
	• Cell-diff soundness: Applying the ANSI update stream emitted by diff(prev, next) to a terminal model holding prev yields a grid cell-for-cell identical to next (including wide-character boundaries and style resets).
	• Undo round-trip: Applying a valid PendingPatch to file state s and then applying its recorded inverse patch yields s identically.
	• Session-tree preservation: Appending or forking a node preserves all existing nodes and ancestor chains unchanged.
8. Agentic change isolation: spec/ is locked read-only during Blood renderer or fuzzy-matcher optimization passes; every Blood change must match Lean 4 cell-diff byte streams and undo state transitions on golden traces and randomized differential fuzz inputs.
9. Reproducible benchmarks & CI Pages deployment: bench/ must emit versioned JSON with fixed terminal dimensions (e.g., 80x24, 160x48), streaming workloads, and warmup counts; GitHub Actions must build and publish site/ to GitHub Pages only after proof, render-parity, undo, and wasm32-unknown-unknown gates pass.

4. Module Layout

• spec/ — Lean 4 executable terminal model, cell-diff emitter, patch apply/undo transitions, session-tree proofs, and golden trace generator.
• tui — Retained double-buffered cell grid, wide-glyph width tables, ANSI/VT diff emitter, markdown/diff widgets, and fuzzy picker.
• tx — Linear PendingPatch and ChildHandle types, unified diff builder, exact search/replace applier, and inverse-patch undo engine.
• session — SessionLog effect, append-only branching session tree, JSONL serializer, and optional sanguine checkpoint signing hook.
• agent — LlmStream, ToolExec, and Approval effects, 4-tool loop (read, write, edit, bash), slash commands, bloodtorch provider adapter, and hematome extension host.
• cli — Native PTY runner (hemoterm), headless JSON mode, and bloodline-compatible deterministic replay flag (--seed).
• bench — Native and wasm32-unknown-unknown frame-diff latency, ANSI byte efficiency, memory, and .wasm size benchmarks with JSON output.
• site — GitHub Pages landing page, developer docs, benchmark charts, and interactive Web Worker terminal playground running hemoterm.wasm.

5. Acceptance Criteria & Milestones

1. M1 — Lean 4 Spec & Proofs: spec/ builds under lake build with zero sorry, proves cell-diff soundness, PendingPatch undo round-trip, and session-tree ancestor preservation, and emits deterministic ANSI/state traces.
2. M2 — Differential TUI & Terminal Parity: tui renders streaming markdown, inline diffs, and fuzzy pickers without full-screen flicker, matching Lean 4 terminal-model grid states across randomized resize, scroll, and style-change fuzz runs on native and wasm32-unknown-unknown.
3. M3 — Linear Edits, Undo & Branching Sessions: Negative compile tests confirm unconsumed PendingPatch and ChildHandle values fail compilation; /undo, /tree, and /fork pass randomized edit/abort sequences and replay identically under bloodline fault schedules.
4. M4 — 4-Tool Loop & Sandboxed Extensions: agent executes read, write, edit, and bash end-to-end with LlmReplay and live provider adapters, and loads/reloads a guest .wasm extension inside hematome while blocking undeclared capability calls.
5. M5 — Benchmarks, Docs & Browser Terminal Playground: bench/ publishes versioned native and Wasm JSON metrics, and CI deploys site/ to GitHub Pages with a responsive live terminal driven by hemoterm.wasm and shareable ?scenario=&seed= links.

6. Key Risks & Mitigations

• Unicode grapheme & wide-character drift: CJK glyphs, emoji sequences, and combining marks cause cursor desync when cell width disagrees between renderer and terminal. Mitigation: Share fixed width tables between spec/ and tui, normalize cells inside the grid model, and fuzz mixed ASCII/CJK/combining streams against the Lean 4 terminal model.
• Partial workspace state on crash or Ctrl+C: Killing an edit tool mid-write can corrupt files. Mitigation: Stage edits through linear PendingPatch buffers, persist inverse patches to SessionLog before commit, and test crash recovery under bloodline.
• Browser terminal input & clipboard quirks: Keybindings like Ctrl+W, Ctrl+T, or Ctrl+N collide with browser tab shortcuts. Mitigation: Bind primary harness actions to non-colliding chords plus slash commands (/tree, /fork, /undo, /ext) and clickable toolbar hints inside site/.
• Noisy CI benchmark runners: Shared GitHub-hosted runners fluctuate in CPU speed. Mitigation: Record runner metadata alongside JSON outputs, report median and IQR across repeated runs, and keep hard CI gates on proofs, ANSI byte budgets, and .wasm size while surfacing timing regressions as warnings.
