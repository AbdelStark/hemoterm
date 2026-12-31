# 06 Security

## What is protected

| Asset | Threat |
|---|---|
| Workspace files | Unwanted, partial or irreversible changes |
| Everything else on the machine | Model output, extensions or a cloned repository reaching it |
| Provider keys | Leaks to logs, commands, extensions, other hosts |
| Session history | Loss, silent modification |
| The terminal | Escape sequences from untrusted text |
| Visitors of the site | Script injection, tracking |

## Trust

| Party | Trust |
|---|---|
| User, their configuration, command line | Trusted |
| hemoterm, compiler, standard library, sibling projects | Trusted, pinned |
| Model provider | Sees prompts and file contents; its output is untrusted |
| Workspace contents | Untrusted. They can contain instructions for the model |
| Command output | Untrusted |
| Extension code | Untrusted. Its manifest is trusted only after approval |
| Share links, scenario and trace files | Untrusted |

Prompt injection is assumed to succeed. Text in a repository can make the model ask for any tool call. The defence is that asking is not doing.

## Controls

| Threat | Control | Specified in |
|---|---|---|
| Unwanted change or command | Approval, asked by default; policy denies by default | RFC-0010 |
| Command that evades a policy rule | Rules match only commands without shell syntax | RFC-0010 |
| File tool leaves the workspace | `RelPath`, resolved root check, no writes through links, `.git` read-only | RFC-0009 |
| Repository configures the agent | No configuration is read from the workspace | RFC-0016 |
| Partial or lost edit | Logged inverse, atomic replace, digests | RFC-0007 |
| Extension overreach | `hematome` manifest, no direct workspace writes, approval on growth | RFC-0012 |
| Key leak | Read from the environment; type without `Show`; removed from child environments; no redirects; HTTPS only | RFC-0009, RFC-0011 |
| Terminal escape injection | Cells cannot hold control characters (INV-SAFE); only the emitter writes to the terminal | RFC-0002 |
| Log tampering | Hash chain detects accidents; signatures detect deliberate changes | RFC-0008 |
| Hostile link or file on the site | Strict parsers, import-free module, content security policy | RFC-0017 |
| Supply chain | Exact pins and hashes, minimal CI permissions | RFC-0019 |

The approval panel shows the exact command and the full diff, with control characters visible as U+FFFD and long lines wrapped, so that nothing can hide outside the view. Input is ignored during the first 150 ms after the panel appears ([RFC-0005](../rfcs/RFC-0005-input-and-commands.md#keymap)), because the user may still be typing. Bidirectional formatting characters are shown as U+FFFD in commands and diffs. If the panel cannot show all rows, its last line says which ones are visible. While the screen is too small to show the panel, no key is an answer.

## What is not protected

- **`bash` is not sandboxed.** An approved command can do whatever the user can, including changing files outside the workspace, reading keys from files and using the network. `--approve all` approves every command.
- Commands' effects cannot be undone.
- An `argv_prefix` rule trusts the named program with any further arguments of plain characters.
- The provider receives file contents and command output that the model reads.
- Session logs and traces are not encrypted.

## Residual exposure

- Between the last digest check and the rename, another process can change the file, and that change is lost ([RFC-0007](../rfcs/RFC-0007-linear-patches-and-commit.md#failure-modes)).
- Between path resolution and use, another local process can replace a directory with a link.
- A change replaces the file. The new one belongs to the user who runs hemoterm, and access control lists, extended attributes and hard links of the old one are lost.
- Undoing a removal restores the content, but with the default mode, because a patch has no mode.
- A child that starts its own session survives `reap`.
- The TLS implementation is unaudited.
- An extension granted `Net` and workspace read can send the workspace to its allowed hosts. The approval text says this when both are present.

## Secrets

Provider keys are named in the configuration by environment variable and never by value. Configuration containing a field called `key` or `api_key` is rejected with an explanation. The signing key is a file with mode 0600; other modes are refused.

## Tests

Each control in the table has at least one test that attacks it, tagged `security`: hostile commands, paths, links, manifests, escape sequences in model text, file names and command output, keys in every output channel, and repositories that contain configuration files.

## Reporting

`SECURITY.md` describes private reporting through the repository host's security advisories. The latest minor version gets fixes. The target for a first answer is 7 days.
