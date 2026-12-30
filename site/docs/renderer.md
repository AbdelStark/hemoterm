# The renderer

A terminal shows a grid of cells. hemoterm keeps the last grid, draws the next one in memory, and sends only the difference.

> [!NOTE]
> This page describes the design. A [prototype](demo.md) and a Lean model exist. The package `tui` is still empty.

## Why the exact bytes are fixed

There are many ways to update a terminal. Each choice here has a rule, so the Lean model and the Blood code must produce the same bytes, and a test can compare them.

## The rules

1. Go through the rows from the top, and through each row up to the last cell that changed.
2. Skip a cell that is equal to the old one.
3. If the rest of the row is blank and at least four cells remain, clear it with one sequence.
4. Otherwise move the cursor if needed, change the style if needed, and send the character.

An update of a grid with the same size never clears the screen.

## Wide characters

Terminals do not agree on the width of every emoji. After a character with a doubtful width, hemoterm stops trusting the position of the cursor and sends an absolute one before the next character. If a terminal disagrees, that one character looks wrong and the rest of the screen stays right.

A wide character fills two cells. When one half is overwritten, the other half becomes blank.

[RFC-0003](../../docs/rfcs/RFC-0003-ansi-diff-emitter.md) has every rule, and [RFC-0002](../../docs/rfcs/RFC-0002-cell-grid-and-width.md) defines cells and widths.
