# Security policy

hemoterm has no program to attack yet. What exists is a specification, a Lean model, prototypes and a website. [docs/spec/06-security.md](docs/spec/06-security.md) has the threat model of the design.

## Report a vulnerability

Use [a private report](https://github.com/AbdelStark/hemoterm/security/advisories/new). Only you and the maintainers can read it.

If that page is not available, open an issue that asks for a private channel and contains no details. Do not describe a vulnerability in a public issue.

Please include the commit, what you did, and what you observed.

The target for a first answer is 7 days.

## In scope

- A flaw in the design that would let the model, an extension or the content of a workspace do something without the approval that the specification requires
- Text that reaches the terminal as a control sequence, in the prototypes or on the website
- Script injection on the website
- A way for a pull request to change what CI runs or publishes with the rights of the repository

Two things are known and documented: `bash` will run with the rights of the user after approval, and prompt injection is assumed to succeed. A way around the approval is a vulnerability. The absence of a sandbox for `bash` is not.

A defect in the Blood compiler or its standard library belongs [upstream](https://github.com/anomalyco/blood).

## Supported versions

The latest minor version gets fixes. There is no release yet, so reports apply to `main`.
