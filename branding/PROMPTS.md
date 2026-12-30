# hemoterm prompts

Give logos, icons and diagrams to a coding agent and ask for SVG: image models miscount grids and lattices, and here the counts are the idea. Give textures and illustrations to an image model.

## Image model: hero illustration

Attach [hero.png](art/hero.png) as a reference if the tool accepts images. Add text afterwards, never in the prompt.

```
Style: precise, flat, editorial scientific illustration, like a well-printed laboratory manual. Not photorealistic, not 3D, not glossy. The background is a single flat colour. One structure colour plus neutrals, and one red. Exactly one element in the whole image is red (#EC2239 on near-black); red appears nowhere else. Leave the left 45% of the frame almost empty for text to be added later. Sharp edges, consistent line weights, no gradients.

Near-black background (#090909). On the right, an engraved counting grid like a hemocytometer seen straight from above: hairline green rules (#4CC38A) forming upright rectangular cells twice as tall as wide, with heavier rules at every seventh column and third row, all lines running past the frame. Many cells hold a simple abstract green glyph-like dash or block, arranged in rows like lines of terminal output, with no readable characters. Five neighbouring cells in one row are filled together as a single solid red block. Everything aligns exactly to the grid. Mood: a microscope slide that is also a terminal.

Do not include: text, letters, numbers, logos, watermarks, blood drops, drips, splatter, gore, wounds, needles, hearts, skulls, vampires, medical crosses, shields, padlocks, glowing particles, people.

Format: 2:1 landscape, at least 2560 x 1280.
```

Reject a result with a second red element, a blood drop, readable text, or a shape that breaks this rule: every element sits on the cell grid. Red cells are cells that differ from the previous frame. In the product, red is for the cursor and a pending approval only, and every status stays written as a word.

## Coding agent: a new diagram or illustration

```
Read branding/AGENTS.md and branding/README.md. Draw <subject> for hemoterm as a hand-written SVG in the style of branding/art/hero.svg. Base every shape on the real mechanism: name the source file or RFC section it comes from before you draw. Use only the colours in branding/tokens.json, with one red element: <what is live>. Text in the drawing uses JetBrains Mono. Render it on ink and on paper, look at both, and show me the renders.
```

## Coding agent: landing page

```
Build the landing page of hemoterm from docs/rfcs/RFC-0017-browser-playground-and-site.md and branding/. The RFC wins on content, accessibility, security and dependencies; the kit wins on look. Copy the fonts and tokens from branding/, with no third-party requests. The hero is the project's real output, drawn in the kit's style: a replayed session in which only the changed cells turn red. Only the red element moves, for under 600 ms, and not under prefers-reduced-motion. The warning about the project's limits is visible without scrolling. End with the specimen label, filled from real build values. Show screenshots at 390 and 1440 px wide.
```

## Coding agent: README header

```
On a new branch, put the lockup from branding/logo/ at the top of README.md with the <picture> snippet in branding/AGENTS.md, and the tagline under it. Keep every existing sentence and warning as it is. Add no badges, emoji or feature grid. Show the README rendered in light and dark mode.
```

## Coding agent: sound

```
Write a small Blood program that synthesizes this sound: one dry key click. Mono, 48 kHz, under one second, peak at -6 dBFS, no samples. Use branding/sound/cue.wav as the reference. Compile it to WebAssembly and play it only after a click.
```
