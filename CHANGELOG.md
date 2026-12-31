# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Versions follow [docs/spec/09-release-and-versioning.md](docs/spec/09-release-and-versioning.md).

## Unreleased

### Added

- Cell grid with `put`, `fill` and `cluster_width`. Text is normalized so controls cannot enter a cell.
- Row emitter: `Renderer.frame` paints changed cells with the RFC-0003 motion, style and erase rules.
- Frame envelope: synchronized output, `fresh` repaint, `invalidate`, scroll hints and table reset.
- Parity runner compares Blood frame bytes with Lean on golden files and random frames.
- Hostile reference terminal checks generated frames against `vt` and three adversary seeds.
- Input decoder: `Decoder.feed` and `tick` turn terminal bytes into keys, pastes and query replies.
- Keymap and slash commands: `keymap`, `Command.parse`, and help text generated into `docs/keys.md`.
- Prompt editor: cluster-safe insertion, deletion, movement, history, and 1 to 8 row painting.
- Screen layout: status bar, editor, overlay and transcript regions, with a minimum size message.
- Transcript: line cache, tail and paged positions, notices and user blocks, and a scroll hint.
- Streaming markdown: headings, lists, quotes, tables, clipped code blocks, and a final one-shot pass.
- Tool cards: status words, collapsed bodies, unified diffs, and wrapped approval diffs.
- File and command pickers: fuzzy ranking with a limit of 50, `@` and `/` opening rules, and insertion of the choice.
- Import-free `hemoterm.wasm` build, with a CI gate for an empty import section and the gzip size budget.
- Frame parity on wasm32: golden files and 2,000 random cases, with equal hashes against the native run.
- Host terminal: raw mode, RFC-0016 setup and exit bytes, a 100 ms synchronized-output query, and restore on exit, trap and fatal signals.
- Host event loop: wait on input, a waker and a deadline; resize; quit on SIGINT, SIGTERM and SIGHUP; one in-flight frame when the terminal is slow; a hidden demo stream.
- Frame byte budgets: the bench runner measures the RFC-0018 workloads, and CI fails a merge that exceeds `bench/budgets.json`.
- Mutants: 15 patches plant bugs in the renderer, and CI fails a pull request if its gates miss one.
- Nightly parity: 200,000 random frames per target and every mutant. A failure opens one issue with the command that repeats it.
- Workspace paths: `RelPath` holds a relative path that cannot name anything outside the workspace, and refuses changes under `.git`.
- Patches: `stage_write` and `stage_edit` compute an exact change in memory as a linear `PendingPatch`, with an exact inverse. Nothing writes to the disk yet.
- Line diffs: `diff_lines` gives hunks with three lines of context, and says when a final newline is missing. Work is bounded, and a diff that would exceed the bound shows the rest as removed and added.
- File store service with an in-memory layer, and a layer that fails or crashes at a chosen operation.
- Atomic commit: `commit_file` checks the digest twice, replaces the file by a rename, and reads it again after an unclear error. It runs over the in-memory store so far.
- Command handles: a running command is a linear value that must be reaped. A scripted layer simulates commands, and another refuses all of them.
- Session lines: every record kind of `hemoterm.session/1` can be written and read, with one valid text for each record and a hash chain. [docs/session-format.md](docs/session-format.md) lists the fields.
- Session tree: `load` reads a log into its branches and head, reports a torn tail, and opens a damaged or newer log read-only.
- Session log service with an in-memory layer and a layer that fails or crashes at a chosen append. Only a patch whose intent record is durable becomes a `LoggedPatch`.
- Recovery: opening a session after a crash decides from the content of each file whether an open edit happened, answers interrupted tool calls, and removes temporary files and empty new directories.
- Undo: `stage_undo` finds the latest change on the active branch and stages its exact inverse. It goes through the same log and commit as an edit, so it stops if the file has changed since.
- Keyed pseudo-random decisions: each value depends only on the seed and on what is decided. Faults of the store and the log can follow rates per million.
- The five services of the agent, and the linear `App`. Closing it discards a pending patch, kills a running command, cancels the stream and records `interrupted` for the open calls. It has no loop yet.
- Session files: a log on disk that only its user can read, one process can open at a time, and a power failure cannot damage before the last synced record. A torn tail moves to a side file.
- File store: changes go to the disk through a synced temporary file and a rename. A link is never followed out of the workspace or into `.git`, and never replaced. A test kills a process 200 times while it changes files, and the next start repairs every one.
- Session tree view: a panel with messages, changes, undos and branches that needs no color. Enter continues from a line, and `f` starts a branch there. A notice counts the changes that stay on disk. No command opens it yet.
- `hemoterm session list`, `show` and `verify` read session files. Text from a log cannot control the terminal, and `verify` exits with 5 if the chain is broken.
- Model replies: `Reply` collects the events of a stream and becomes a record of the session. A request is built from the active path, and signed reasoning goes back only behind an unchanged prefix. `LlmReplay` plays scripted replies, cut by a seed.
- The `read`, `write` and `edit` tools. A change is refused if the file is not what the model saw last, also after a restart and after a move to another branch.
- Schemas, argument checks and error texts for the four tools, and the system prompt `prompt/1`. `docs/tools.md` shows what a model gets.
- The turn loop: `App.step` sends a message to the model, runs the calls of its reply one by one, asks before a change or a command, and draws the frames. If the session log fails, nothing more is done. Only tests run it so far.
- Esc interrupts a turn in every phase. A command is stopped at its timeout and killed 2 seconds later. A model request that failed before its first event is repeated up to four times.
- Command runner: `bash` in its own process group, without input and without keys in its environment. Background jobs end with the command.
- Approval modes `ask`, `edits`, `all` and `deny`, an `a` key that allows a tool or one exact command for the session, and an end of the turn after five denials in a row. The panel names the file and says when rows are hidden. [docs/approval.md](docs/approval.md) explains them.
- Policy files, `hemoterm.policy/1`, that answer approval questions from rules. What no rule allows is denied, and a `deny` always wins. [docs/approval.md](docs/approval.md#policy-files) is the reference. No command reads one yet.
- `@` opens a list of the files in the workspace, and `/` one of the commands. Typing filters it, and a mark shows the selection. `Store.list_files` leaves out directories such as `.git` and `node_modules`, and stops at 50,000 files.
- Request builder and stream parser for the `messages` wire format, version 2026-10-21. Signed reasoning goes back unchanged, and text blocks stay apart. Nothing connects to a server yet.
- The same for the `chat` wire format. Calls that arrive interleaved are put in order.
- Replies over HTTPS in tasks of their own, with timeouts, cancellation and a limit for a reader that is slow. The key does not leave the request header. [docs/providers.md](docs/providers.md) is the reference. No command uses it yet.
- Configuration file `hemoterm.config/1`. A mistake stops hemoterm with `HT701`, the field and the line. No file in the workspace is read. [docs/configuration.md](docs/configuration.md) is the reference. No command uses the values yet.
- Scenarios `hemoterm.scenario/1`: a file and a seed decide a whole run, with faults and a virtual clock. [docs/scenarios.md](docs/scenarios.md) is the reference. Only tests run them yet.

### Fixed

- `Grid.put` checks only the cells beside each write. It scanned the whole row after every cell, so a frame took time quadratic in the width.
- A change through a linked directory is refused. It could write to a place that the approval did not name, such as `.github` behind a link in `src`. A path in other letter case than on the disk is refused too.
- PageUp and PageDown scroll the transcript. The keys were listed, but did nothing.
- A terminal that reads slowly no longer gets a garbled screen. The event loop dropped frames that it had counted as shown.

## [0.1.0-alpha.1] - 2026-12-30

### Added

- Specification: overview, architecture, security and 19 RFCs.
- Prototypes of the renderer, service wiring, refused programs and terminal exit.
- Lean model of widths, styles, cells, grids, terminal operations, a terminal and the renderer.
- Proofs for the model: grids stay well formed, terminal operations survive encoding and decoding, and the painted rows equal the next grid.
- Blood workspace with empty packages, and a check for programs that must not compile.
- Website with a landing page, a demo of the renderer prototype and guides, published from `main`.
- Apache License 2.0.
- Contributor, security and changelog files, and a bug template that asks people not to attach session logs or traces from private work.
- CI fails a pull request that changes specification and implementation paths together, unless it has the `spec-change` label.
- CI fails when `LICENSE` is missing.
- Release workflow that builds the specification archive, writes `SHA256SUMS`, and publishes a pre-release from a tag.
