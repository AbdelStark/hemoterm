# Edits and undo

> [!NOTE]
> This page describes the design. None of it is implemented yet.

## The path of an edit

1. The agent asks for a change. It becomes a `PendingPatch`, and nothing is written.
2. You see the difference and approve or deny it.
3. If you deny it, the patch is discarded.
4. If you approve it, the reverse of the patch goes into the session log first. Then the file is replaced in one step.

`PendingPatch` is a linear type: a value that must be used exactly once. Code that drops it on some path does not compile. Only a logged patch can reach the disk, so the order of step 4 is checked by the compiler too.

## Undo

`/undo` applies the reverse patch. It restores the exact bytes, and it refuses if someone else has changed the file since.

## What cannot be undone

- **Commands.** `bash` runs with your rights and is not sandboxed. What it did stays done.
- **A change by another process at the wrong moment.** Between the last check and the replacement there is a short window in which such a change can be lost.
- **Several files at once.** Each file has its own patch.

## Branches

A session is a tree that only grows. `/fork` starts a new branch from an earlier message, and the old branch stays as it was.

The details are in [RFC-0007](../../docs/rfcs/RFC-0007-linear-patches-and-commit.md), [RFC-0008](../../docs/rfcs/RFC-0008-session-tree-and-log.md) and [the security model](../../docs/spec/06-security.md).
