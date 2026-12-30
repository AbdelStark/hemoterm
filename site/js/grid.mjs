// Cells, the prototype's module, and a small terminal that understands what the prototype sends.
export const GREEN = 78 << 1 // foreground colour 78, not bold
const CELL = 8
const blank = () => ({ glyph: ' ', style: 0, kind: 1 })
export const blankGrid = (rows, cols) => Array.from({ length: rows * cols }, blank)

/** Reads `spec/data/width.tsv`: start, end and width of each range, in order. */
export function widths(tsv) {
  const ranges = tsv.split('\n').filter((l) => l && !l.startsWith('#')).map((l) => {
    const [from, to, width] = l.split('\t')
    return [parseInt(from, 16), parseInt(to, 16), Number(width)]
  })
  return (scalar) => {
    let low = 0
    let high = ranges.length - 1
    while (low <= high) {
      const middle = (low + high) >> 1
      const [from, to, width] = ranges[middle]
      if (scalar < from) high = middle - 1
      else if (scalar > to) low = middle + 1
      else return width
    }
    return 1
  }
}

/** Puts text on a grid. Lines that start with `+` are green. Zero-width characters are left out. */
export function layout(text, rows, cols, width) {
  const cells = blankGrid(rows, cols)
  let end = [0, 0]
  text.split('\n').slice(0, rows).forEach((line, row) => {
    const style = line.startsWith('+') ? GREEN : 0
    let col = 0
    for (const glyph of line) {
      const n = width(glyph.codePointAt(0))
      if (n === 0) continue
      if (col + n > cols) break
      cells[row * cols + col] = { glyph, style, kind: n }
      if (n === 2) cells[row * cols + col + 1] = { glyph: '', style, kind: 0 }
      col += n
    }
    end = [row, col]
  })
  return { cells, end }
}

export const same = (a, b) => a.glyph === b.glyph && a.style === b.style && a.kind === b.kind

/** Asks the module for the bytes that turn one grid into the other. */
export function diff(module, prev, next, rows, cols) {
  const e = new WebAssembly.Instance(module, {}).exports
  e.__wasm_call_ctors?.()
  const size = rows * cols * CELL
  const put = (cells) => {
    const at = e.blood_alloc(size, 16) >>> 0
    const view = new DataView(e.memory.buffer, at, size)
    cells.forEach((cell, i) => {
      view.setUint32(i * CELL, cell.kind ? cell.glyph.codePointAt(0) : 0, true)
      view.setUint16(i * CELL + 4, cell.style, true)
      view.setUint8(i * CELL + 6, cell.kind)
    })
    return at
  }
  const a = put(prev)
  const b = put(next)
  const room = size * 8 + 64
  const out = e.blood_alloc(room, 16) >>> 0
  const n = e.htsite_diff(a, size, b, size, rows, cols, out, room) >>> 0
  if (n === 0xffffffff) throw new Error('The renderer refused the grid.')
  return new Uint8Array(e.memory.buffer, out, n).slice()
}

/** Applies bytes to a grid. Anything the prototype never sends is an error. */
export function terminal(cells, bytes, rows, cols, width) {
  const grid = cells.slice()
  let row = 0
  let col = 0
  let style = 0
  const text = new TextDecoder('utf-8', { fatal: true }).decode(bytes)
  for (const [token, params, final] of text.matchAll(/\x1b\[([\d;]*)([A-Za-z])|[^]/gu)) {
    const numbers = (params ?? '').split(';').map(Number)
    if (final === 'H') [row, col] = [(numbers[0] || 1) - 1, (numbers[1] || 1) - 1]
    else if (final === 'C') col += numbers[0] || 1
    else if (final === 'K') for (let c = col; c < cols; c++) grid[row * cols + c] = blank()
    else if (final === 'm') {
      for (let i = 0; i < numbers.length; i++) {
        if (numbers[i] === 0) style = 0
        else if (numbers[i] === 1) style |= 1
        else if (numbers[i] === 39) style &= 1
        else if (numbers[i] === 38 && numbers[i + 1] === 5) { style = (style & 1) | (numbers[i + 2] << 1); i += 2 }
        else throw new Error(`Unexpected style ${params}`)
      }
    } else {
      if (final || token < ' ') throw new Error(`Unexpected sequence ${JSON.stringify(token)}`)
      const n = width(token.codePointAt(0))
      if (row >= rows || col + n > cols) throw new Error('A character was sent outside the grid.')
      grid[row * cols + col] = { glyph: token, style, kind: n }
      if (n === 2) grid[row * cols + col + 1] = { glyph: '', style, kind: 0 }
      col += n
    }
  }
  return grid
}
