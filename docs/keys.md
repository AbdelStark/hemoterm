# Keys and commands

Generated from the keymap and the command table in `tui/`.

A line that starts with `/` is a command. A line that starts with a space is sent to the model.

## Keys

| Key | Idle or streaming | Picker | Tree | Approval |
|---|---|---|---|---|
| Enter | Submit | Choose | Move the head to the line |  |
| Alt+Enter | New line |  |  |  |
| Ctrl+J | New line |  |  |  |
| Esc | Interrupt | Close | Close | Deny |
| Ctrl+C | Interrupt | Close | Close | Deny |
| y | Insert | Filter |  | Approve |
| n | Insert | Filter |  | Deny |
| a | Insert | Filter |  | Approve for the session |
| f | Insert | Filter | Start a branch at the line |  |
| Up | History or move | Move | Move | Scroll the diff |
| Down | History or move | Move | Move | Scroll the diff |
| PageUp | Scroll the transcript |  | Move by 10 lines | Scroll the diff |
| PageDown | Scroll the transcript |  | Move by 10 lines | Scroll the diff |
| Ctrl+E | Expand or collapse |  |  | Expand or collapse |
| Ctrl+G | Repaint | Repaint | Repaint | Repaint |
| Ctrl+A | Line start |  |  |  |
| Ctrl+U | Delete to start |  |  |  |
| Ctrl+K | Delete to end |  |  |  |

Ctrl+C twice within 1 s quits. No action uses Ctrl+W, Ctrl+T, Ctrl+N, Ctrl+Tab, Ctrl+L, Ctrl+R, Ctrl+D or Ctrl+P.

## Commands

| Command | Action |
|---|---|
| `/tree` | Open the session tree |
| `/fork [node]` | Start a new branch at a node |
| `/undo` | Revert the latest applied change on the active branch |
| `/model [name]` | Choose a configured model |
| `/ext load DIR` | Load an extension |
| `/ext reload NAME` | Reload an extension |
| `/ext unload NAME` | Unload an extension |
| `/ext list` | List extensions |
| `/replay FILE` | Play a recorded run in a read-only view |
| `/help` | List commands and keys |
| `/quit` | Exit |

A line that starts with `/` and matches no command is an error. Start the line with a space to send that text to the model.

If the terminal does not bracket pastes, a newline in a paste submits. `/help` reports that limit.
