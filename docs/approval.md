# Approval

The model can ask for any change and any command. Approval decides which of them happen. [RFC-0010](rfcs/RFC-0010-approval-policy.md) has the design and the reasons. The code is in `agent/approval.blood`. No command uses it yet.

`bash` is [not a sandbox](tools.md#limits-of-bash). So approval is the only barrier between what the model writes and what your user account can do.

## Modes

| `--approve` | Change a file | Run a command | Load an extension | Call an extension |
|---|---|---|---|---|
| `ask`, the default | asks | asks | asks | yes |
| `edits` | yes | asks | asks | yes |
| `all` | yes | yes | asks | yes |
| `deny` | no | no | no | no |

Reading a file never asks. A file that an extension wants to change is asked about like any other change. `/undo` is your own action, so it does not ask.

Without a terminal there is nobody to ask. Each `asks` in the table is then a denial with the reason `no terminal`.

`all` gives the model everything that you can do. The status bar shows the mode in every frame.

## The question

The panel names the file and shows the whole diff, or the whole command. If it does not fit, its last line says which rows you see, for example `[1 to 11 of 40 rows. Up, Down, PageUp, PageDown]`. Read to the end before you answer: a long command can hide its last line below the panel.

| Key | Answer |
|---|---|
| `y` | Yes, this time |
| `a` | Yes, and do not ask again in this session. For a change, this holds for the tool, `edit` or `write`, and every file. For a command, it holds only for exactly this text |
| `n`, Esc, Ctrl+C | No |

Keys do nothing during the first 150 ms after the panel is drawn, because you may still be typing. They also do nothing while the screen is too small to show the panel.

What `a` allows is not saved. After a restart, hemoterm asks again. It answers only questions, so it cannot turn a denial into a yes.

## After a denial

The file and its directory stay as they were, and the model is told that you said no. After 5 denials in a row, the turn ends.

Each decision is a record of kind `approval` in the [session log](session-format.md). Its `source` is `user` for a key, and `auto` if the mode or an earlier `a` decided.
