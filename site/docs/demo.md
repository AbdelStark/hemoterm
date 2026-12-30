# The demo

[The grid on the front page](https://abdelstark.github.io/hemoterm/#chamber) runs the prototype of the renderer.

> [!NOTE]
> It is not hemoterm. There is no agent, no model and no shell behind it. "Stream a reply" types a fixed text.

## What runs

[`docs/spec/evidence/renderer/diff.blood`](../../docs/spec/evidence/renderer/diff.blood) is compiled to WebAssembly without changes. A second file, [`site/demo/site.blood`](../../site/demo/site.blood), makes it callable from the page. The module imports nothing, so it cannot reach the page or the network.

For each change of the text:

1. The page puts the text on a grid of cells.
2. The module compares it with the grid that is on the screen and returns bytes.
3. A small terminal, written in JavaScript, applies these bytes to the old grid.
4. The page draws the result, and stops with an error if it is not the grid of step 1.

## How to read it

- **Green ground:** the cell changed in the last frame.
- **Red:** the cursor.
- **ESC[…:** a control sequence. `ESC[4;1H` moves to row 4, column 1. `ESC[K` clears the rest of a row. `ESC[38;5;78m` selects a colour.
- **The comparison:** the number of bytes to draw the same grid from blank.

Some characters are two cells wide, such as 血. The width comes from [the table of the specification](../../spec/README.md). The prototype holds one character per cell, so the page leaves out combining marks and joined emoji fall apart. The design handles both.

## What is planned

The site will run the real program over a workspace in memory, with sessions that you can replay from a link. [RFC-0017](../../docs/rfcs/RFC-0017-browser-playground-and-site.md) describes it.
