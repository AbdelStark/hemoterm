# RFC-0005: Input decoding, keymap and slash commands

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M2

## Summary

A pure decoder turns terminal bytes into key events. A fixed keymap avoids the chords that browsers reserve, and every action that changes state is also a slash command. The command set is the PRD's six plus `/help` and `/quit`.

## Motivation

The same binary logic runs in a native terminal and in a browser tab. PRD section 6 notes that Ctrl+W, Ctrl+T and Ctrl+N belong to the browser. Input arrives as bytes on both targets, so one decoder serves both and can be replayed.

## Goals

- Every action works in a browser tab without a reserved chord.
- The decoder gives the same events for any split of the same bytes.
- Pasted text never triggers an action.

## Non-Goals

- User-defined key bindings, mouse input, the enhanced keyboard protocol.

## Proposed Design

```blood
@derive(Copy, Eq, Show) pub enum Key {
    Char { c: u32 }, Ctrl { c: u8 }, Alt { c: u32 }
    Enter, AltEnter, Tab, BackTab, Backspace, Delete, Escape
    Up, Down, Left, Right, Home, End, PageUp, PageDown
}
@derive(Eq, Show) pub enum Input {
    Key { key: Key }, Paste { text: str }, Reply { bytes: Vec<u8> }, Notice { text: str }
}

pub struct Decoder { priv pending: Vec<u8>, priv since_ms: u64, priv paste: Option<Vec<u8>> }
pub fn Decoder.new() -> Decoder
pub fn Decoder.feed(mut d: Decoder, bytes: [u8], now_ms: u64, mut out: Vec<Input>)
/// Resolves a lone ESC after 25 ms.
pub fn Decoder.tick(mut d: Decoder, now_ms: u64, mut out: Vec<Input>)
```

The decoder accepts UTF-8, C0 controls, `ESC` plus a character as Alt, and the CSI and SS3 forms of the keys above with optional modifier parameters. `Ctrl.c` is the C0 byte. `Alt.c` is the scalar after `ESC`. Modifier parameters other than those that select `BackTab` or `AltEnter` leave the base key unchanged. An unknown but complete sequence is dropped. `ESC` alone waits 25 ms for a continuation. An incomplete escape sequence that is still unfinished after 25 ms becomes `Escape`, and the remaining bytes are decoded as ordinary input. Invalid UTF-8 becomes U+FFFD. Between `CSI 200 ~` and `CSI 201 ~`, all bytes are paste content, limited to 1 MiB; the excess is dropped and the decoder emits `Notice` with the text `paste truncated at 1 MiB`.

Terminal replies to queries are recognized and passed to the host as `Input.Reply`, not to the editor. A reply is a complete CSI sequence whose final byte is `R`, `c` or `n`, or a private mode report ending in `$ y`, such as the mode 2026 report.

### Keymap

| Key | Idle or streaming | Picker | Tree | Approval |
|---|---|---|---|---|
| Enter | Submit | Choose | Move the head to the line | |
| Alt+Enter, Ctrl+J | New line | | | |
| Esc | Interrupt the running turn | Close | Close | Deny |
| Ctrl+C | Interrupt; twice within 1 s quits | Close | Close | Deny |
| y, n | Insert | Filter | | Approve, deny |
| a | Insert | Filter | | Approve, and approve this tool for the session |
| f | Insert | Filter | Start a branch at the line | |
| Up, Down | History when the editor has one line, else move | Move | Move | Scroll the diff |
| PageUp, PageDown | Scroll the transcript | | Move by 10 lines | Scroll the diff |
| Ctrl+E | Expand or collapse the last card | | | Expand |
| Ctrl+G | Repaint the screen | Repaint | Repaint | Repaint |
| Ctrl+A, Ctrl+U, Ctrl+K | Line start, delete to start, delete to end | | | |

- INV-KEY: no action depends on Ctrl+W, Ctrl+T, Ctrl+N, Ctrl+Tab, Ctrl+L, Ctrl+R, Ctrl+D or Ctrl+P.

A key pressed before the approval panel was drawn does not count as an answer: the panel ignores input for 150 ms after it first appears.

### Commands

| Command | Action |
|---|---|
| `/tree` | Open the session tree; Enter moves the head to the selected node |
| `/fork [node]` | Start a new branch at a node, by default at the last user message |
| `/undo` | Revert the latest applied change on the active branch |
| `/model [name]` | Choose a configured model |
| `/ext load DIR`, `/ext reload NAME`, `/ext unload NAME`, `/ext list` | Manage extensions |
| `/replay FILE` | Play a recorded run in a read-only view |
| `/help`, `/quit` | List commands and keys; exit |

A line starting with `/` that matches no command is an error and is not sent to the model. To send such text, start it with a space. Commands that change state are refused while a turn runs, except `/quit`, which interrupts first.

```blood
pub enum Command { Tree, Fork { node: Option<u64> }, Undo, Model { name: Option<str> }, Ext { op: ExtOp }, Replay { path: str }, Help, Quit }
pub fn Command.parse(line: str) -> Command fails { CommandError }
```

### Failure modes

| Failure | Response |
|---|---|
| Paste contains `CSI 201 ~` | The paste ends there and the rest is ordinary input, so a newline in it submits. Terminals are expected to strip this sequence from pastes; tool approval still applies |
| Terminal does not bracket pastes | Newlines submit. The host enables bracketed paste at start; `/help` mentions the limit |
| Slow link splits an arrow key by over 25 ms | Read as Esc and characters; Esc only interrupts |

## Alternatives Considered

- **Use the first-party `terminal` package's decoder.** Rejected with that package in [RFC-0001](RFC-0001-toolchain-and-packages.md#alternatives-considered).
- **Send browser key events instead of bytes.** More precise. Rejected: the site's terminal already produces bytes, and two paths would need two test suites.
- **Configurable keys.** Not requested. A table can become data later.

## Drawbacks

- Ctrl+W does not delete a word, which shell users expect.
- The 25 ms wait delays a lone Esc.

## Migration / Rollout

New code. Adding a command is a minor change; changing a key needs a changelog entry.

## Testing Strategy

- Table of at least 80 byte sequences and expected inputs.
- Property: any chunking of a sequence with equal timestamps gives equal events.
- A paste containing `\n/undo\n` inserts text and runs nothing.
- An approval panel that receives `y` within 150 ms stays open.
- INV-KEY checked against the keymap table by a unit test.
- `Command.parse` for each command, missing arguments, and unknown names.

## Open Questions

None.

## References

- PRD sections 2 and 6, browser input risk.
