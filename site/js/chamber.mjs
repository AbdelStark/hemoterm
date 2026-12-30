// The grid at the top of the landing page. The text field holds what should be on the grid, the
// prototype computes bytes, and the grid is drawn from those bytes.
import { blankGrid, diff, GREEN, layout, same, terminal, widths } from './grid.mjs'

const $ = (id) => document.getElementById(id)
const field = $('field')
const screen = $('screen')
const first = field.value
const still = matchMedia('(prefers-reduced-motion: reduce)')
let rows, cols, shown, module, width, timer
let nodes = []

function size() {
  const style = getComputedStyle($('chamber'))
  return [Number(style.getPropertyValue('--rows')), Number(style.getPropertyValue('--cols'))]
}

function build() {
  [rows, cols] = size()
  shown = blankGrid(rows, cols)
  screen.replaceChildren(...shown.map(() => document.createElement('i')))
  nodes = [...screen.children]
}

/** The cell of the text cursor, in the same steps as `layout`. */
function cursor() {
  const { cells, end: [row, col] } = layout(field.value.slice(0, field.selectionEnd), rows, cols, width)
  return cells.length && Math.min(row, rows - 1) * cols + Math.min(col, cols - 1)
}

function mark() {
  const at = cursor()
  nodes.forEach((node, i) => node.classList.toggle('live', i === at))
}

function clip() {
  const at = field.selectionEnd
  const lines = field.value.split('\n').slice(0, rows).map((line) => {
    let col = 0
    let out = ''
    for (const glyph of line) {
      col += width(glyph.codePointAt(0))
      if (col > cols) break
      out += glyph
    }
    return out
  })
  const text = lines.join('\n')
  if (text !== field.value) { field.value = text; field.setSelectionRange(at, at) }
}

function escape(bytes) {
  const out = []
  for (const [token] of new TextDecoder().decode(bytes).matchAll(/\x1b\[[\d;]*[A-Za-z]|[^\x1b]+/g)) {
    const node = document.createElement(token[0] === '\x1b' ? 'b' : 'span')
    node.textContent = token[0] === '\x1b' ? `ESC${token.slice(1)}` : token.replaceAll(' ', '\u2423')
    out.push(node, ' ')
  }
  return out
}

const count = (n, word) => `${n} ${word}${n === 1 ? '' : 's'}`

function update() {
  clip()
  const next = layout(field.value, rows, cols, width).cells
  const bytes = diff(module, shown, next, rows, cols)
  if (bytes.length) {
    const drawn = terminal(shown, bytes, rows, cols, width)
    if (!drawn.every((cell, i) => same(cell, next[i]))) throw new Error('The bytes do not lead to the expected grid.')
    let changed = 0
    drawn.forEach((cell, i) => {
      const differs = !same(cell, shown[i])
      changed += differs
      nodes[i].textContent = cell.glyph === ' ' ? '' : cell.glyph
      nodes[i].className = [differs && 'changed', cell.style === GREEN && 'green', cell.kind === 2 && 'wide', cell.kind === 0 && 'tail'].filter(Boolean).join(' ')
    })
    shown = drawn
    $('count').textContent = `${count(changed, 'cell')} changed, ${count(bytes.length, 'byte')} sent.`
    $('whole').textContent = `Drawing the whole grid would take ${diff(module, blankGrid(rows, cols), next, rows, cols).length}.`
    $('bytes').replaceChildren(...escape(bytes))
  }
  mark()
}

const attempt = (work) => { try { work() } catch (error) { clearInterval(timer); $('count').textContent = error.message; $('whole').textContent = '' } }
const stop = () => { clearInterval(timer); timer = undefined }

/** Types into the field at the cursor, a few characters at a time, or at once if motion is off. */
function play(text) {
  stop()
  const pieces = still.matches ? [text] : text.match(/[^]{1,3}/gu)
  const step = () => {
    const piece = pieces.shift()
    if (piece === undefined) return stop()
    field.setRangeText(piece, field.value.length, field.value.length, 'end')
    attempt(update)
  }
  step()
  timer = setInterval(step, 90)
}

const lines = (n) => field.value.split('\n').slice(0, n).join('\n')
const actions = {
  stream: () => { field.value = lines(3); attempt(update); play(cols > 20 ? '\nA reply arrives in small pieces.\n+ One frame for each piece.' : '\nA reply comes\nin pieces.\n+ like this.') },
  wide: () => { field.value = `${lines(3)}\n血液 takes four.`; field.setSelectionRange(field.value.length, field.value.length); attempt(update) },
  reset: () => { field.value = first; field.setSelectionRange(first.length, first.length); attempt(update) },
}

async function start() {
  const [table, compiled] = await Promise.all([
    fetch(new URL('../demo/width.tsv', import.meta.url)).then((r) => r.text()),
    WebAssembly.compileStreaming(fetch(new URL('../demo/renderer-prototype.wasm', import.meta.url))),
  ])
  width = widths(table)
  module = compiled
  build()
  // Two frames, so that the first thing on the page is a small change and not a full drawing.
  field.value = first.split('\n').slice(0, 2).join('\n')
  update()
  field.value = first
  field.setSelectionRange(first.length, first.length)
  update()
  field.disabled = false
  for (const button of document.querySelectorAll('[data-do]')) {
    button.disabled = false
    button.addEventListener('click', () => { stop(); actions[button.dataset.do]() })
  }
  field.addEventListener('input', () => { stop(); attempt(update) })
  document.addEventListener('selectionchange', () => { if (document.activeElement === field) mark() })
  addEventListener('resize', () => {
    const [r, c] = size()
    if (r !== rows || c !== cols) { stop(); build(); attempt(update) }
  })
}
start().catch((error) => { $('count').textContent = `The renderer did not start. ${error.message}` })
