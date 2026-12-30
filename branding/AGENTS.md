# Instructions for agents: hemoterm branding

Read this before you create or change anything people see: a page, README header, diagram, image, slide, release note or terminal theme. [README.md](README.md) holds the full guidelines.

## In short

- Idea: the counting chamber. Tagline: "Only the cells that changed."
- Default ground: ink. Structure colour: `#4CC38A` on ink, `#1C7A4F` on paper. Live red: `#EC2239` on ink, `#C20F25` on paper.
- Fonts: Archivo for the name and headlines, JetBrains Mono for the rest of the interface and all data.
- What makes a drawing true here: every element sits on the cell grid. Red cells are cells that differ from the previous frame. In the product, red is for the cursor and a pending approval only, and every status stays written as a word.

## Rules

1. Use the files in this folder. Do not redraw, trace or regenerate the logo.
2. Take colours and fonts from [tokens.css](tokens.css). Do not add a colour.
3. One red element per composition, and it is the live one.
4. No blood drops, drips, gore, vampires, medical crosses, shields or padlocks. Also avoid: glitch effects, Matrix rain, scanlines, robot mascots, sparkle icons.
5. Write the name in lowercase. Use short sentences and no superlatives.
6. Never remove, shorten or push down a warning. hemoterm is under construction. Show recorded or replayed sessions as what they are, and do not present a mock-up as the running program.
7. Publish a number only from a benchmark or proof report of the same commit.
8. The specification wins over this kit on content, accessibility, security and dependencies. For the site, read [the site RFC](../docs/rfcs/RFC-0017-browser-playground-and-site.md).
9. Self-host everything. No third-party fonts, scripts or images.

## Which file to use

| Need | File |
|---|---|
| README header | `logo/lockup-dark.svg` and `logo/lockup-light.svg` in a `<picture>` element |
| Browser tab | `icons/favicon.svg`, with `icons/favicon.ico` as fallback |
| Home screen | `icons/apple-touch-icon.png` |
| Avatar or package icon | `icons/icon-512.png` |
| Link preview, repository social preview | `social/card.png` |
| Slide or article image | `art/hero.png` |
| One-colour print or inline icon | `logo/mark-mono.svg` |
| Animated logo | `motion/mark-dark.svg` or `motion/mark-light.svg` |

README header:

```html
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="branding/logo/lockup-dark.svg">
  <img src="branding/logo/lockup-light.svg" alt="hemoterm" height="64">
</picture>
```

## Before you finish

- Render the result on ink and on paper, and at the smallest size it will have. Look at it.
- Count the red elements: one.
- Check contrast: 4.5 for text, 3 for shapes.
- Check that it still makes sense in greyscale and with motion off.
- Ask whether the picture would suit a sibling project just as well. If so, start again from the idea.

## Ask the maintainer first

Changing the logo, the palette, the tagline or this folder; using the official Blood logo in any modified form; publishing anything outside this repository.
