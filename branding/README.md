# hemoterm branding kit

![Only the cells that changed.](social/card.png)

A terminal interface and a small coding agent, written in Blood. This folder holds its visual identity: guidelines (this file), [instructions for coding agents](AGENTS.md), [prompts](PROMPTS.md) and the assets.

## The idea: the counting chamber

A hemocytometer is a glass slide engraved with a fine grid, used to count blood cells under a microscope. A terminal is also a grid of cells, and the job of the hemoterm renderer is to find the few that changed.

## The family

hemoterm is one of five sibling projects: sanguine, bloodline, bloodtorch, hemoterm and hematome. The Blood language owns the red drop, so the siblings are the laboratory: each shows something you learn from blood once it has been drawn. They share five rules.

1. **No drops.** No drips, splatter, fangs, hearts, needles or gore either. The drop means the language. It appears only as the official Blood logo, unmodified, in a "written in Blood" credit.
2. **Red is what is live.** One red thing per composition. Never use red for decoration, backgrounds or body text.
3. **Structure wears the tube colour.** Laboratories colour-code tube caps by what is inside. Each project has one, and it colours everything that is neither red nor neutral.
4. **The picture must be true.** Every shape comes from the real mechanism. If a drawing would suit a sibling just as well, reject it.
5. **Say the limits at the same volume.** No "unbreakable", no "provably safe".

## Logo

Ruled lines that cross past their corners, as engraved on the glass, making a 3 x 3 grid of upright cells. One cell is filled red: the one that changed, and also the cursor.

| File | Use |
|---|---|
| [mark-dark.svg](logo/mark-dark.svg), [mark-light.svg](logo/mark-light.svg) | The mark on ink and on paper |
| [mark-mono.svg](logo/mark-mono.svg) | One colour, taken from `currentColor` |
| [lockup-dark.svg](logo/lockup-dark.svg), [lockup-light.svg](logo/lockup-light.svg), [lockup-mono.svg](logo/lockup-mono.svg) | Mark and name; the name is stored as paths |

- `dark` files go on dark backgrounds and `light` files on light ones.
- Keep clear space of a quarter of the mark's height on every side.
- Use the full mark from 24 px up. Below that, use the [favicon](icons/favicon.svg): a 2 x 2 grid with one red cell.
- Do not recolour, rotate, outline, add effects, or change the number of elements.
- The name is always lowercase, also at the start of a sentence.

## Colour

| Role | On ink | On paper | Contrast on ink / paper |
|---|---|---|---|
| Ground | `#090909` (ink) | `#F3EEE6` (paper) | |
| Text | `#F3EEE6` | `#090909` | 17.2 / 17.2 |
| Structure: heparin green | `#4CC38A` | `#1C7A4F` | 9.0 / 4.6 |
| Live red | `#EC2239` | `#C20F25` | 4.6 / 5.4 |

Green is a laboratory tube colour (heparin) and the colour of old terminals. The default ground is **ink**. Every text pair passes WCAG AA (4.5). Colour is never the only signal: the live element also differs in position, shape or fill.

[tokens.css](tokens.css) and [tokens.json](tokens.json) hold these values.

## Type

- **Archivo** for the name and headlines: weight 700, width 112%, tracking -2%.
- **JetBrains Mono** for labels, captions, code and numbers.

Both are in `fonts/` (Latin subset) under the SIL Open Font License; keep the licence files next to them.

## Art direction

Engraved glass seen from straight above: hairlines, heavier lines at regular intervals, monospaced text locked to the grid. Everything snaps to a cell. Real sessions make the best images.

**Avoid:** glitch effects, Matrix rain, scanlines, robot mascots, sparkle icons. Also avoid the red cross, red crescent and red crystal, which are protected emblems, and glossy 3D red cells.

[hero.png](art/hero.png) is the main drawing without text, at 2560 x 1280, with [its SVG source](art/hero.svg). [card.png](social/card.png) is the 1280 x 640 social card.

## Voice

Short declarative sentences. Name the mechanism, then the limit. At most one blood pun per page, never explained.

> Only the cells that changed.

- Four tools: read, write, edit, bash.
- Every edit has a way back.

**Limit to state:** hemoterm is under construction. Show recorded or replayed sessions as what they are, and do not present a mock-up as the running program.

These lines describe what version 0.1 is meant to do. Before publishing one, check it against the current state of the project.

## Motion and sound

- **Motion:** the red cell jumps from one changed cell to the next. Nothing else redraws. One movement, under 600 ms, only the red element, off under `prefers-reduced-motion`. See [mark-dark.svg](motion/mark-dark.svg) and [mark-light.svg](motion/mark-light.svg).
- **Sound:** one dry key click. [cue.wav](sound/cue.wav) is mono, 48 kHz and under a second. Play it only after a click.

## Specimen label

The shared signature for site footers and release images: a thin ruled box in JetBrains Mono, like the label on a tube. Every field is a real value from the build.

```
SPECIMEN   hemoterm <version>
DRAWN      <commit>   <date>
TOOLCHAIN  blood <version>
STATUS     <status from the README>
```
