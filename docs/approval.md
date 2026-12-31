# Approval

The model can ask for any change and any command. Approval decides which of them happen. [RFC-0010](rfcs/RFC-0010-approval-policy.md) has the design and the reasons. The code is in `agent/approval.blood` and `agent/policy.blood`. No command uses it yet.

`bash` is [not a sandbox](tools.md#limits-of-bash). So approval is the only barrier between what the model writes and what your user account can do.

## Modes

| `--approve` | Change a file | Run a command | Load an extension | Call an extension |
|---|---|---|---|---|
| `ask`, the default | asks | asks | asks | yes |
| `edits` | yes | asks | asks | yes |
| `all` | yes | yes | asks | yes |
| `policy` | rules | rules | rules | rules |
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

## Policy files

A policy file answers without a person, for example in CI. What no rule allows is denied.

```json
{
  "schema": "hemoterm.policy/1",
  "rules": [
    {"allow": "change", "paths": ["src/", "docs/"]},
    {"deny": "change", "paths": ["src/generated/"]},
    {"allow": "command", "argv_prefix": ["git", "status"]},
    {"allow": "command", "exact": "make test 2>&1 | tail -50"}
  ]
}
```

The order of the rules has no meaning. A `deny` that matches wins over every `allow`.

| Rule for | Fields | Matches |
|---|---|---|
| `change` | `paths` | The file with exactly this path from the root of the workspace. With `/` at the end, every file below that directory: `src/` matches `src/a`, but not `src2/a`. A `deny` ignores letter case |
| `command` | `argv_prefix` | A command that starts with these words. It may contain only ASCII letters, digits, spaces and `_ . / : = @ , + -`. Any other character, such as a quote, `;`, `$` or a line break, means no match |
| `command` | `exact` | A command that is exactly this text |
| `extension` | `name`, `manifest_sha256` | Loading this extension with this manifest, and calls of its tools. A `deny` may leave out the digest, and then covers every version |

Write the longest prefix that works. A prefix limits how a command looks, not what it does: `["git"]` also allows `git -c core.pager=...`, which runs any program. A `deny` for a command is only a reminder for the same reason, since the same effect has many spellings. Deny by not allowing.

A file with an unknown field, a repeated field or a rule that could never match is refused as a whole. hemoterm does not look for policy files in the workspace, because a cloned repository could then grant itself rights.

## After a denial

The file and its directory stay as they were, and the model is told that you said no. After 5 denials in a row, the turn ends.

Each decision is a record of kind `approval` in the [session log](session-format.md). Its `source` is `user` for a key, `auto` if the mode or an earlier `a` decided, and `policy:` with the number of the rule if a policy file did. It is `policy` alone if no rule matched.
