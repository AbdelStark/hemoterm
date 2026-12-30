import Hemoterm.Grid
import Hemoterm.Op
import Hemoterm.Style
import Hemoterm.Term

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style

structure Caps where
  sync : Bool
  deriving DecidableEq, Repr, BEq

structure Scroll where
  top : Nat
  bottom : Nat
  n : Nat
  deriving DecidableEq, Repr, BEq

structure Pen where
  ops : List Op
  style : Style
  pos : Pos
  visible : Bool

def blankPen (visible : Bool) : Pen :=
  { ops := [], style := defaultStyle, pos := .arbitrary 0, visible }

def emitOps (pen : Pen) (ops : List Op) : Pen :=
  { pen with ops := pen.ops ++ ops }

def cellAt (grid : Grid) (row col : Nat) : Cell :=
  getCell (grid.cells.getD row []) col

def styleAt (tables : Tables) (ix : Nat) : Style :=
  tables.styles.getD ix defaultStyle

def cellWidth (cell : Cell) : Nat :=
  if cell.kind = .lead then 2 else 1

def glyphChars (tables : Tables) (glyph : Nat) : List Char :=
  if glyph ≥ clusterBit then
    match tables.clusters[glyph - clusterBit]? with
    | some text => text.toList
    | none => [' ']
  else
    [Char.ofNat glyph]

def stableCell (tables : Tables) (cell : Cell) : Bool :=
  if cell.glyph ≥ clusterBit then false
  else
    match (glyphChars tables cell.glyph) with
    | [c] => stableScalar c
    | _ => false

def scrollValid (size : Size) (hint : Scroll) : Bool :=
  hint.top < hint.bottom && hint.bottom ≤ size.rows &&
    1 ≤ hint.n && hint.n < hint.bottom - hint.top

def scrolledGrid (grid : Grid) (hint : Scroll) : Grid :=
  scrollGrid grid { top := hint.top, bottom := hint.bottom } hint.n

def rowLast (prev next : Grid) (row : Nat) : Nat :=
  let cols := next.size.cols
  let rec walk (c last : Nat) : Nat :=
    if c ≥ cols then last
    else if cellAt prev row c == cellAt next row c then walk (c + 1) last
    else walk (c + 1) (c + 1)
  walk 0 0

def blankFrom (next : Grid) (row : Nat) : Nat :=
  let rec walk (c : Nat) : Nat :=
    if c = 0 then 0
    else if cellAt next row (c - 1) == blankCell then walk (c - 1)
    else c
  walk next.size.cols

def motion (pos : Pos) (row col : Nat) : List Op :=
  match pos with
  | .known r c =>
    if r = row && c = col then []
    else if r = row && c < col then [.cuf (col - c)]
    else [.cup row col]
  | .arbitrary _ => [.cup row col]

def moveTo (pen : Pen) (row col : Nat) : Pen :=
  let ops := motion pen.pos row col
  { pen with ops := pen.ops ++ ops, pos := .known row col }

def styleTransition (src dst : Style) : List Op :=
  if src == dst then []
  else if dst == defaultStyle then [.sgrReset]
  else [.sgr (sgrParams src dst)]

def setPen (pen : Pen) (dst : Style) : Pen :=
  { pen with ops := pen.ops ++ styleTransition pen.style dst, style := dst }

def cursorTrust (tables : Tables) (cols row col : Nat) (cell : Cell) : Pos :=
  let next := col + cellWidth cell
  if next ≥ cols || !stableCell tables cell then .arbitrary row
  else .known row next

def frameUnchanged (prev next : Grid) (cur cur' : Cursor) (fresh : Bool) : Bool :=
  !fresh && prev == next && cur == cur'

def frameHideOrSync (pen : Pen) (caps : Caps) : Pen :=
  if caps.sync then emitOps pen [.beginSync]
  else if pen.visible then { emitOps pen [.hideCursor] with visible := false }
  else pen

def frameFresh (pen : Pen) (fresh : Bool) : Pen × Bool :=
  if fresh then
    ({ emitOps pen [.sgrReset, .cup 0 0, .clear] with
        style := defaultStyle
        pos := .known 0 0 }, true)
  else
    (pen, false)

def frameScroll (pen : Pen) (prev : Grid) (hint : Option Scroll) : Pen × Grid :=
  match hint with
  | none => (pen, prev)
  | some hint =>
    if scrollValid prev.size hint then
      let pen := emitOps pen [.setScrollRegion hint.top hint.bottom, .scrollUp hint.n, .resetScrollRegion]
      ({ pen with pos := .arbitrary 0 }, scrolledGrid prev hint)
    else
      (pen, prev)

def rowSkip (prev next : Grid) (row col : Nat) : Bool :=
  let cell := cellAt next row col
  cell == cellAt prev row col || cell.kind = .tail

def rowErase (next : Grid) (row col last : Nat) : Bool :=
  col ≥ blankFrom next row && last - col ≥ 4

def rowPaint (tables : Tables) (pen : Pen) (next : Grid) (row col : Nat) : Pen :=
  let cell := cellAt next row col
  let pen := moveTo pen row col
  let pen := setPen pen (styleAt tables cell.style)
  let pen := emitOps pen ((glyphChars tables cell.glyph).map Op.write)
  { pen with pos := cursorTrust tables next.size.cols row col cell }

def paintCols (tables : Tables) (prev next : Grid) (row last : Nat) : Pen → Nat → Pen
  | pen, col =>
    if col ≥ last then pen
    else if rowSkip prev next row col then paintCols tables prev next row last pen (col + 1)
    else if rowErase next row col last then
      let pen := setPen (moveTo pen row col) defaultStyle
      emitOps pen [.eraseLine]
    else
      paintCols tables prev next row last (rowPaint tables pen next row col) (col + 1)
termination_by _ col => last - col

def frameRows (tables : Tables) (pen : Pen) (prev next : Grid) : Pen :=
  let rec walk (pen : Pen) (row : Nat) : Pen :=
    if row ≥ next.size.rows then pen
    else
      let last := rowLast prev next row
      walk (paintCols tables prev next row last pen 0) (row + 1)
  walk pen 0

def framePenReset (pen : Pen) : Pen :=
  setPen pen defaultStyle

def frameCursor (pen : Pen) (cur' : Cursor) : Pen :=
  if cur'.visible then
    let pen := moveTo pen cur'.row cur'.col
    if pen.visible then pen
    else { emitOps pen [.showCursor] with visible := true }
  else if pen.visible then
    { emitOps pen [.hideCursor] with visible := false }
  else pen

def frameSyncEnd (pen : Pen) (caps : Caps) : Pen :=
  if caps.sync then emitOps pen [.endSync] else pen

def emitOpsOf (tables : Tables) (prev next : Grid) (cur cur' : Cursor)
    (hint : Option Scroll) (caps : Caps) (fresh : Bool) : List Op :=
  if frameUnchanged prev next cur cur' fresh then []
  else
    let fresh := fresh || prev.size != next.size
    let pen := blankPen cur.visible
    let pen := frameHideOrSync pen caps
    let (pen, cleared) := frameFresh pen fresh
    let prev := if cleared then Grid.blank next.size else prev
    let (pen, prev) := frameScroll pen prev hint
    let pen := frameRows tables pen prev next
    let pen := framePenReset pen
    let pen := frameCursor pen cur'
    let pen := frameSyncEnd pen caps
    pen.ops

def emit (tables : Tables) (prev next : Grid) (cur cur' : Cursor)
    (hint : Option Scroll) (caps : Caps) (fresh : Bool) : List Char :=
  (emitOpsOf tables prev next cur cur' hint caps fresh).flatMap Op.encode

def charsOf (text : String) : List Char :=
  text.toList

def home : Cursor :=
  { row := 0, col := 0, visible := true }

def hidden : Cursor :=
  { row := 0, col := 0, visible := false }

def noSync : Caps :=
  { sync := false }

def withSync : Caps :=
  { sync := true }

def putAt (grid : Grid) (tables : Tables) (row col : Nat) (text : String) (style : Style) :
    Grid × Tables :=
  let clusters := text.toList.map String.singleton
  let (grid, tables, _) := put grid tables row col grid.size.cols clusters style
  (grid, tables)

def blank6 : Grid :=
  Grid.blank { rows := 1, cols := 6 }

def blank8 : Grid :=
  Grid.blank { rows := 1, cols := 8 }

def blank24 : Grid :=
  Grid.blank { rows := 2, cols := 4 }

def showing (tables : Tables) (grid : Grid) (cur : Cursor) : Term :=
  { grid
    tables
    pen := defaultStyle
    pos := if cur.visible then .known cur.row cur.col else .arbitrary cur.row
    region := fullRegion grid.size.rows
    visible := cur.visible
    step := 0
    pending := []
    clusterRow := 0
    clusterCol := 0 }

def reconstructs (tables : Tables) (prev next : Grid) (cur cur' : Cursor)
    (hint : Option Scroll) (caps : Caps) (fresh : Bool) : Bool :=
  match decode (emit tables prev next cur cur' hint caps fresh) with
  | none => false
  | some ops =>
    let start := if fresh then Grid.blank next.size else prev
    let t := Term.run blankAdv (showing tables start cur) ops
    t.grid.cells == next.cells && t.pen == defaultStyle

#guard emit emptyTables blank6 blank6 home home none noSync false = []
#guard emit emptyTables blank6 blank6 home { row := 0, col := 2, visible := true } none noSync false =
  charsOf "\u001b[?25l\u001b[1;3H\u001b[?25h"
#guard
  let (next, tables) := putAt blank6 emptyTables 0 0 "a" defaultStyle
  emit tables blank6 next home home none noSync false =
    charsOf "\u001b[?25l\u001b[Ha\u001b[H\u001b[?25h"
#guard
  let (next, tables) := putAt blank6 emptyTables 0 0 "ab" defaultStyle
  emit tables blank6 next home home none noSync false =
    charsOf "\u001b[?25l\u001b[Hab\u001b[H\u001b[?25h"
#guard
  let (next, tables) := putAt blank6 emptyTables 0 0 "中" defaultStyle
  emit tables blank6 next home home none noSync false =
    charsOf "\u001b[?25l\u001b[H中\u001b[H\u001b[?25h"
#guard
  let (g, tables) := putAt blank6 emptyTables 0 0 "😀" defaultStyle
  let (next, tables) := putAt g tables 0 2 "x" defaultStyle
  emit tables blank6 next home home none noSync false =
    charsOf "\u001b[?25l\u001b[H😀\u001b[1;3Hx\u001b[H\u001b[?25h"
#guard
  let bold := styled .default .default boldBit
  let (next, tables) := putAt blank6 emptyTables 0 0 "a" bold
  emit tables blank6 next home home none noSync false =
    charsOf "\u001b[?25l\u001b[H\u001b[1ma\u001b[m\u001b[H\u001b[?25h"
#guard
  let red := styled (.indexed 1) .default 0
  let (next, tables) := putAt blank6 emptyTables 0 0 "a" red
  emit tables blank6 next home home none noSync false =
    charsOf "\u001b[?25l\u001b[H\u001b[31ma\u001b[m\u001b[H\u001b[?25h"
#guard
  let c256 := styled (.indexed 16) .default 0
  let (next, tables) := putAt blank6 emptyTables 0 0 "a" c256
  emit tables blank6 next home home none noSync false =
    charsOf "\u001b[?25l\u001b[H\u001b[38;5;16ma\u001b[m\u001b[H\u001b[?25h"
#guard
  let rgb := styled (.rgb 1 2 3) .default 0
  let (next, tables) := putAt blank6 emptyTables 0 0 "a" rgb
  emit tables blank6 next home home none noSync false =
    charsOf "\u001b[?25l\u001b[H\u001b[38;2;1;2;3ma\u001b[m\u001b[H\u001b[?25h"
#guard
  let both := styled (.indexed 2) (.indexed 3) (boldBit + underlineBit)
  let (next, tables) := putAt blank6 emptyTables 0 0 "a" both
  emit tables blank6 next home home none noSync false =
    charsOf "\u001b[?25l\u001b[H\u001b[1;4;32;43ma\u001b[m\u001b[H\u001b[?25h"
#guard
  let (prev, tables) := putAt blank8 emptyTables 0 5 "XXX" defaultStyle
  emit tables prev blank8 home home none noSync false =
    charsOf "\u001b[?25l\u001b[1;6H   \u001b[H\u001b[?25h"
#guard
  let (prev, tables) := putAt blank8 emptyTables 0 4 "XXXX" defaultStyle
  emit tables prev blank8 home home none noSync false =
    charsOf "\u001b[?25l\u001b[1;5H\u001b[K\u001b[H\u001b[?25h"
#guard
  let (next, tables) := putAt blank6 emptyTables 0 0 "a" defaultStyle
  emit tables blank6 next home home none noSync true =
    charsOf "\u001b[?25l\u001b[m\u001b[H\u001b[2Ja\u001b[H\u001b[?25h"
#guard
  let (next, tables) := putAt blank6 emptyTables 0 0 "a" defaultStyle
  emit tables blank6 next home home none withSync false =
    charsOf "\u001b[?2026h\u001b[Ha\u001b[H\u001b[?2026l"
#guard emit emptyTables blank6 blank6 home hidden none noSync false =
  charsOf "\u001b[?25l"
#guard emit emptyTables blank6 blank6 hidden home none noSync false =
  charsOf "\u001b[H\u001b[?25h"
#guard
  let (prev, tables) := putAt blank24 emptyTables 0 0 "ab" defaultStyle
  let (prev, tables) := putAt prev tables 1 0 "cd" defaultStyle
  let (next, _) := putAt blank24 tables 0 0 "cd" defaultStyle
  emit tables prev next home home (some { top := 0, bottom := 2, n := 1 }) noSync false =
    charsOf "\u001b[?25l\u001b[1;2r\u001b[1S\u001b[r\u001b[H\u001b[?25h"
#guard
  let (prev, tables) := putAt blank6 emptyTables 0 0 "abcd" defaultStyle
  let (next, tables) := putAt prev tables 0 1 "X" defaultStyle
  let (next, tables) := putAt next tables 0 3 "Y" defaultStyle
  emit tables prev next home home none noSync false =
    charsOf "\u001b[?25l\u001b[1;2HX\u001b[CY\u001b[H\u001b[?25h"
#guard
  let (prev, tables) := putAt blank6 emptyTables 0 2 "a" defaultStyle
  let (next, tables) := putAt prev tables 0 0 "b" defaultStyle
  emit tables prev next home home none noSync false =
    charsOf "\u001b[?25l\u001b[Hb\u001b[H\u001b[?25h"
#guard
  let (g, tables) := putAt blank6 emptyTables 0 0 "中" defaultStyle
  let (next, tables) := putAt g tables 0 0 "a" defaultStyle
  emit tables g next home home none noSync false =
    charsOf "\u001b[?25l\u001b[Ha \u001b[H\u001b[?25h"
#guard
  let (prev, tables) := putAt blank24 emptyTables 1 0 "z" defaultStyle
  let (next, tables) := putAt prev tables 1 1 "y" defaultStyle
  emit tables prev next home home none noSync false =
    charsOf "\u001b[?25l\u001b[2;2Hy\u001b[H\u001b[?25h"
#guard
  let (next, tables) := putAt blank6 emptyTables 0 0 "a" defaultStyle
  emit tables blank6 next hidden hidden none noSync false =
    charsOf "\u001b[Ha"
#guard
  let (next, tables) := putAt blank6 emptyTables 0 4 "中" defaultStyle
  emit tables blank6 next home home none noSync false =
    charsOf "\u001b[?25l\u001b[1;5H中\u001b[H\u001b[?25h"
#guard
  let (prev, tables) := putAt blank6 emptyTables 0 0 "a" defaultStyle
  emit tables prev prev home home none noSync false = []
#guard
  let (next, tables) := putAt blank6 emptyTables 0 0 "a" defaultStyle
  reconstructs tables blank6 next home home none noSync false
#guard
  let (g, tables) := putAt blank6 emptyTables 0 0 "😀" defaultStyle
  let (next, tables) := putAt g tables 0 2 "x" defaultStyle
  reconstructs tables blank6 next home home none noSync false
#guard
  let (prev, tables) := putAt blank8 emptyTables 0 4 "XXXX" defaultStyle
  reconstructs tables prev blank8 home home none noSync false

end Hemoterm
