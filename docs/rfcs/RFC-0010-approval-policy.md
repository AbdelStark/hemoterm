# RFC-0010: Approval policy

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: M4

## Summary

Every change and every command passes through `Approval.decide` before it happens. Five layers implement it: ask, edits only, everything, policy file and deny. Policy files default to denial, and command rules match only commands that contain no shell syntax.

## Motivation

PRD section 2 requires "interactive inline diff confirmation, auto-approve mode, or non-interactive CI policy handlers". Since `bash` is not sandboxed, approval is the only barrier between model output and the user's machine.

## Goals

- The default asks before any change or command.
- A policy cannot be widened by quoting, chaining or substitution in a command.
- Each decision and its source are in the session log.

## Non-Goals

- Judging whether a command is dangerous.
- Per-project policy files. A cloned repository must not be able to grant itself rights.

## Proposed Design

```blood
namespace hemoterm.agent
pub enum ApprovalRequest {
    Change { tool: str, patch: view hemoterm.tx.Patch }
    Command { command: str }
    ExtLoad { name: str, manifest_sha256: str, grants: Vec<str> }
    ExtCall { tool: str, args_json: str }
}
pub enum Verdict { Approve { source: str }, Deny { reason: str, source: str }, Ask }
```

| `--approve` | Change | Command | Extension load | Extension call |
|---|---|---|---|---|
| `ask` (default) | Ask | Ask | Ask | Approve |
| `edits` | Approve | Ask | Ask | Approve |
| `all` | Approve | Approve | Ask | Approve |
| `policy` | Rules | Rules | Rules | Rules |
| `deny` | Deny | Deny | Deny | Deny |

`read` never asks. An extension call needs no question of its own, because its authority was approved at load time and its file changes return as patches that are asked about separately ([RFC-0012](RFC-0012-sandboxed-extensions.md#workspace-writes)). `/undo` is a user action and does not ask.

`Ask` puts the App in `Deciding` and shows the diff or the command. The `a` key adds the tool to a session-only allow list; for `bash` it adds the exact command text. The list is not saved.

In headless mode there is nobody to ask, so `Ask` becomes `Deny` with reason `no terminal`.

### Policy file, `hemoterm.policy/1`

```json
{
  "schema": "hemoterm.policy/1",
  "rules": [
    {"allow": "change", "paths": ["src/", "docs/"]},
    {"deny": "change", "paths": ["src/generated/"]},
    {"allow": "command", "argv_prefix": ["git", "status"]},
    {"allow": "command", "exact": "make test 2>&1 | tail -50"},
    {"allow": "extension", "name": "fmt", "manifest_sha256": "<64 hex>"}
  ]
}
```

- A matching `deny` wins over any `allow`. Without a match, the verdict is denial.
- `paths` entries match a file exactly, or everything below a directory when they end in `/`. In a `deny` they also match in other letter case, because the file system may ignore it.
- `argv_prefix` applies only if the command consists of `A-Z a-z 0-9`, space and `_ . / : = @ , + -`. The command is split at spaces and compared word by word. Any other character means that this rule does not match.
- A word in `argv_prefix` that could never match, because it is empty or has another character, is an error.
- `exact` compares the whole command string.
- `extension` matches a load by name and digest, and a call by the name in `ext_<name>_`. `manifest_sha256` is required in an `allow`. A `deny` without it covers every version, and a `deny` with it covers only the load.
- The verdict source is `policy:<rule index>`, counted from 0, or `policy` if no rule matched.
- Unknown fields, repeated fields and unknown schemas are errors at start.

`argv_prefix` limits the shape of a command, not its effect. `["git"]` also allows `git -c core.pager=...` forms. The documentation recommends the longest prefix that works.

### Failure modes

| Failure | Response |
|---|---|
| Policy file missing or invalid | Exit code 2 before the session starts |
| Denial | The tool result states the reason; the model may continue |
| 5 consecutive denials in one turn | The turn ends with a notice |

## Alternatives Considered

- **Regular expressions for commands.** Flexible. Rejected: anchoring and escaping mistakes silently widen a rule.
- **Parse shell syntax and check every simple command.** Rejected: a parser that disagrees with `bash` is a bypass.
- **Ask about each extension call.** Rejected: frequent questions teach people to press `y`.
- **`all` also loads extensions silently.** Rejected: a load grants lasting authority.

## Drawbacks

- `argv_prefix` refuses harmless quoted arguments.
- `--approve all` gives the model the user's full authority. The status bar shows the mode in every frame.

## Migration / Rollout

M4. Rule kinds can be added within version 1 only if older readers reject them, which the unknown-field rule ensures.

## Testing Strategy

- The mode table, all cells, interactive and headless.
- At least 40 hostile commands against `["git","status"]`: `;`, `&&`, `|`, backticks, `$()`, newline, tab, quotes, `~`, `*`, a prefix such as `git statusx`, and non-ASCII spaces. None is approved.
- Deny wins regardless of rule order.
- Denying a change leaves the file and its directory untouched and records `approval`.
- The `a` key does not survive a restart.

## Open Questions

None.

## References

- PRD section 2 (`Approval`), M4.
