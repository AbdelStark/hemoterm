# 10 Glossary

| Term | Meaning |
|---|---|
| Adversary | In the model and the hostile terminal: supplies behaviour on which real terminals disagree |
| App | The linear state machine that runs the agent loop |
| Approval | The decision whether a change or command may happen; also the service that makes it |
| Block | One item of the transcript: user text, reply, tool card or notice |
| Branch | A path from a node to the root of the session tree |
| Capability | In Blood manifests (`caps`): permission of a package to use host services. In extensions: a grant in the manifest |
| Card | The display of one tool call |
| Cell | One column of one row, with a glyph and a style |
| Chain | SHA-256 values that link each log line to the previous one |
| Change isolation | The rule that specification and implementation change in separate pull requests |
| Checkpoint | A log record with the chain value and its signature |
| Child | A process started by the `bash` tool |
| Cluster | A grapheme cluster: what a reader sees as one character |
| Commit | Applying a logged patch to the file; also the log record that confirms it |
| Core | The packages `tui`, `tx`, `session` and `agent` |
| Digest | SHA-256 of a file's bytes |
| Emitter | The function from two grids to terminal bytes |
| Extension | A sandboxed WebAssembly module with a manifest that adds tools |
| Frame | One drawn grid and the bytes that show it |
| Fuel | `hematome`'s bound on the work of a guest |
| Golden file | Expected output written by the Lean executable |
| Head | The node after which the next record is appended |
| Headless | Running without a terminal interface, `hemoterm run` |
| Hint, scroll hint | A claim that rows moved up, used only to save bytes |
| Intent | The log record with patch and inverse, written before a commit |
| Junk | Unknown cell content that a terminal leaves when half of a wide glyph is overwritten |
| Layer | A Blood implementation of a service |
| Linear | Of a Blood value: must be consumed exactly once |
| Mailbox | The `/call` mount through which an extension gets arguments and returns results |
| Node | A log record that is part of the conversation tree |
| Overlay | Where an extension's writes are kept until they become patches; also a panel above the editor |
| Patch | A change to one file with old and new bytes |
| Pen | The style a terminal applies to the next glyph |
| Policy | A file of rules that answers approval requests |
| Refused program | A test that passes if the compiler rejects it |
| Round | One model reply within a turn |
| Scenario | A file that fixes workspace, replies, commands and input of a run |
| Service | A Blood interface that a function declares with `needs` |
| Splice | One replaced range within a patch |
| Stable glyph | A glyph after which all terminals agree on the cursor position |
| Tail | The second cell of a wide glyph |
| Trace | A recorded run |
| Trap | The immediate end of a Blood program after a failed check |
| Turn | Everything from a prompt until the agent waits again |
| Twin | The corrected version of a refused program, which must compile |
