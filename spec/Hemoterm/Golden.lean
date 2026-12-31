import Hemoterm.Emit
import Hemoterm.Grapheme
import Hemoterm.Json
import Hemoterm.Patch
import Hemoterm.Session
import Hemoterm.Sha256
import Hemoterm.Width

namespace Hemoterm

open Hemoterm.Grid
open Hemoterm.Style
open Hemoterm.Width
open Hemoterm.Grapheme

inductive CheckOutcome where
  | ok
  | mismatch (line : Nat) (detail : String)
  | invalid (line : Nat) (detail : String)

def jsonNatField (value : Json) (key : String) : Option Nat :=
  (jsonField value key).bind jsonNat

def jsonBoolField (value : Json) (key : String) : Option Bool :=
  (jsonField value key).bind jsonBool

def jsonStrField (value : Json) (key : String) : Option String :=
  (jsonField value key).bind jsonStr

def encodeColor : Color → Json
  | .default => .str "default"
  | .indexed n => .obj [("i", .num n)]
  | .rgb r g b => .obj [("rgb", .arr [.num r, .num g, .num b])]

def decodeColor : Json → Option Color
  | .str "default" => some .default
  | value =>
    match jsonNatField value "i" with
    | some n => some (.indexed n)
    | none =>
      match jsonField value "rgb" with
      | some (.arr [.num r, .num g, .num b]) =>
        if r ≥ 0 && g ≥ 0 && b ≥ 0 then some (.rgb r.toNat g.toNat b.toNat) else none
      | _ => none

def encodeStyle (style : Style) : Json :=
  .obj [("fg", encodeColor style.fg), ("bg", encodeColor style.bg), ("attrs", .num style.attrs)]

def decodeStyle (value : Json) : Option Style := do
  let fg ← (jsonField value "fg").bind decodeColor
  let bg ← (jsonField value "bg").bind decodeColor
  let attrs ← jsonNatField value "attrs"
  some { fg, bg, attrs }

def encodeKind : Kind → Json
  | .tail => .num 0
  | .narrow => .num 1
  | .lead => .num 2

def decodeKind : Json → Option Kind
  | .num 0 => some .tail
  | .num 1 => some .narrow
  | .num 2 => some .lead
  | _ => none

def encodeCell (cell : Cell) : Json :=
  .arr [.num cell.glyph, .num cell.style, encodeKind cell.kind]

def decodeCell : Json → Option Cell
  | .arr [glyph, style, kind] => do
    let glyph ← jsonNat glyph
    let style ← jsonNat style
    let kind ← decodeKind kind
    some { glyph, style, kind }
  | _ => none

def encodeRow (row : Row) : Json :=
  .arr (row.map encodeCell)

def decodeRow (value : Json) : Option Row := do
  let items ← jsonArr value
  items.mapM decodeCell

def encodeGrid (grid : Grid) : Json :=
  .obj
    [ ("rows", .num grid.size.rows)
    , ("cols", .num grid.size.cols)
    , ("cells", .arr (grid.cells.map encodeRow))
    ]

def decodeGrid (value : Json) : Option Grid := do
  let rows ← jsonNatField value "rows"
  let cols ← jsonNatField value "cols"
  let cellsJson ← (jsonField value "cells").bind jsonArr
  let cells ← cellsJson.mapM decodeRow
  some { size := { rows, cols }, cells }

def encodeTables (tables : Tables) : Json :=
  .obj
    [ ("styles", .arr (tables.styles.map encodeStyle))
    , ("clusters", .arr (tables.clusters.map Json.str))
    ]

def decodeTables (value : Json) : Option Tables := do
  let stylesJson ← (jsonField value "styles").bind jsonArr
  let clustersJson ← (jsonField value "clusters").bind jsonArr
  let styles ← stylesJson.mapM decodeStyle
  let clusters ← clustersJson.mapM jsonStr
  some { styles, clusters }

def encodeCursor (cur : Cursor) : Json :=
  .obj [("row", .num cur.row), ("col", .num cur.col), ("visible", .bool cur.visible)]

def decodeCursor (value : Json) : Option Cursor := do
  let row ← jsonNatField value "row"
  let col ← jsonNatField value "col"
  let visible ← jsonBoolField value "visible"
  some { row, col, visible }

def encodeHint : Option Scroll → Json
  | none => .null
  | some hint => .obj [("top", .num hint.top), ("bottom", .num hint.bottom), ("n", .num hint.n)]

def decodeHint : Json → Option (Option Scroll)
  | .null => some none
  | value => do
    let top ← jsonNatField value "top"
    let bottom ← jsonNatField value "bottom"
    let n ← jsonNatField value "n"
    some (some { top, bottom, n })

def encodeCaps (caps : Caps) : Json :=
  .obj [("sync", .bool caps.sync)]

def decodeCaps (value : Json) : Option Caps := do
  let sync ← jsonBoolField value "sync"
  some { sync }

def charsUtf8 (chars : List Char) : List UInt8 :=
  (String.ofList chars).toUTF8.toList

def encodeFileState : FileState → Json
  | .absent => .null
  | .present bytes => .str (toHex bytes)

def decodeFileState : Json → Option FileState
  | .null => some .absent
  | .str hex => (fromHex hex).map FileState.present
  | _ => none

def encodeSplice (splice : Splice) : Json :=
  .obj [("skip", .num splice.skip), ("old", .str (toHex splice.old)), ("new", .str (toHex splice.new))]

def decodeSplice (value : Json) : Option Splice := do
  let skip ← jsonNatField value "skip"
  let old ← (jsonStrField value "old").bind fromHex
  let new ← (jsonStrField value "new").bind fromHex
  some { skip, old, new }

def encodeChange : Change → Json
  | .create bytes => .obj [("create", .str (toHex bytes))]
  | .remove bytes => .obj [("remove", .str (toHex bytes))]
  | .edit splices => .obj [("edit", .arr (splices.map encodeSplice))]

def decodeChange (value : Json) : Option Change :=
  match jsonStrField value "create" with
  | some hex => (fromHex hex).map Change.create
  | none =>
    match jsonStrField value "remove" with
    | some hex => (fromHex hex).map Change.remove
    | none =>
      match (jsonField value "edit").bind jsonArr with
      | some items => (items.mapM decodeSplice).map Change.edit
      | none => none

def encodePatch (patch : Patch) : Json :=
  .obj
    [ ("path", .str patch.path)
    , ("pre", encodeFileState patch.pre)
    , ("post", encodeFileState patch.post)
    , ("change", encodeChange patch.change)
    , ("madeDirs", .num patch.madeDirs)
    ]

def decodePatch (value : Json) : Option Patch := do
  let path ← jsonStrField value "path"
  let pre ← (jsonField value "pre").bind decodeFileState
  let post ← (jsonField value "post").bind decodeFileState
  let change ← (jsonField value "change").bind decodeChange
  let madeDirs ← jsonNatField value "madeDirs"
  some { path, pre, post, change, madeDirs }

def kindName : Body → String
  | .session => "session"
  | .user => "user"
  | .assistant => "assistant"
  | .toolCall => "tool_call"
  | .approval => "approval"
  | .intent _ _ => "intent"
  | .commit _ _ => "commit"
  | .abort _ => "abort"
  | .toolResult => "tool_result"
  | .head _ => "head"
  | .fork _ => "fork"
  | .ext => "ext"
  | .checkpoint => "checkpoint"

/-- The model keeps only what paths, the head and undo depend on. An intent is known by the id of its line. -/
def decodeBody (id : Nat) (kind : String) (body : Json) : Option Body :=
  match kind with
  | "session" => some .session
  | "user" => some .user
  | "assistant" => some .assistant
  | "tool_call" => some .toolCall
  | "approval" => some .approval
  | "tool_result" => some .toolResult
  | "ext" => some .ext
  | "checkpoint" => some .checkpoint
  | "intent" =>
    match jsonField body "reverts" with
    | some .null => some (.intent id none)
    | some value => (jsonNat value).map fun n => .intent id (some n)
    | none => none
  | "commit" => do
    let intent ← jsonNatField body "intent"
    let recovered ← jsonBoolField body "recovered"
    some (.commit intent recovered)
  | "abort" => (jsonNatField body "intent").map Body.abort
  | "head" => (jsonNatField body "to").map Body.head
  | "fork" => (jsonNatField body "to").map Body.fork
  | _ => none

def encodeId : Option Nat → Json
  | none => .null
  | some n => .num n

/-- One appended record: its time and its body as the session file has it. -/
structure SessionOp where
  time : Nat
  kind : String
  body : Json

def decodeSessionOp (value : Json) : Option SessionOp := do
  let time ← jsonNatField value "t"
  let kind ← jsonStrField value "kind"
  let body ← jsonField value "body"
  some { time, kind, body }

def sessionPrefix (id : Nat) (record : Record) (op : SessionOp) : String :=
  jsonPrint <|
    .obj
      [ ("id", .num id)
      , ("parent", encodeId record.parent)
      , ("t", .num op.time)
      , ("kind", .str (kindName record.body))
      , ("body", op.body)
      ]

def sessionLine (prevChain : List UInt8) (id : Nat) (record : Record) (op : SessionOp) :
    String × List UInt8 :=
  let printed := sessionPrefix id record op
  let hashed := String.ofList printed.toList.dropLast ++ ","
  let chain := sha256 (prevChain ++ hashed.toUTF8.toList)
  (hashed ++ "\"chain\":\"" ++ toHex chain ++ "\"}", chain)

def sessionFile (log : Log) (ops : List SessionOp) : String :=
  let rec walk (prev : List UInt8) (id : Nat) : List (Record × SessionOp) → List String
    | [] => []
    | (record, op) :: rest =>
      let (line, chain) := sessionLine prev id record op
      line :: walk chain (id + 1) rest
  String.intercalate "\n" (walk (List.replicate 32 0) 0 (log.records.zip ops)) ++
    (if log.records.isEmpty then "" else "\n")

def encodePaths (log : Log) : Json :=
  .arr <| (List.range log.length).map fun i =>
    match log[i]? with
    | some record =>
      if record.body.isNode then .arr ((log.path i).map fun (n : Nat) => .num (Int.ofNat n)) else .null
    | none => .null

def clustersOfFuel : Nat → List Char → List String
  | 0, _ => []
  | _, [] => []
  | fuel + 1, chars =>
    let cluster := firstCluster chars
    String.ofList cluster :: clustersOfFuel fuel (chars.drop cluster.length)

def clustersOf (text : String) : List String :=
  clustersOfFuel (text.length + 1) text.toList

def paint (grid : Grid) (tables : Tables) (row col : Nat) (text : String) (style : Style) :
    Grid × Tables :=
  let (grid, tables, _) := put grid tables row col grid.size.cols (clustersOf text) style
  (grid, tables)

def blankFrame (rows cols : Nat) : Grid :=
  Grid.blank { rows, cols }

def diffCase (tables : Tables) (prev next : Grid) (cur cur2 : Cursor)
    (hint : Option Scroll) (caps : Caps) (fresh : Bool) : String :=
  let bytes := toHex (charsUtf8 (emit tables prev next cur cur2 hint caps fresh))
  jsonPrint <|
    .obj
      [ ("tables", encodeTables tables)
      , ("prev", encodeGrid prev)
      , ("next", encodeGrid next)
      , ("cur", encodeCursor cur)
      , ("cur2", encodeCursor cur2)
      , ("hint", encodeHint hint)
      , ("caps", encodeCaps caps)
      , ("fresh", .bool fresh)
      , ("bytes", .str bytes)
      ]

def patchOutputs (path : String) (file : Option Bytes) (request : Json) : Option Json :=
  let staged : Option Patch :=
    match jsonStrField request "op" with
    | some "write" =>
      match (jsonStrField request "content").bind fromHex with
      | some content => stageWrite path file content
      | none => none
    | some "edit" =>
      match file, (jsonStrField request "old").bind fromHex, (jsonStrField request "new").bind fromHex,
          jsonBoolField request "all" with
      | some base, some old, some new, some all => stageEdit path base old new all
      | _, _, _, _ => none
    | some "apply" => (jsonField request "patch").bind decodePatch
    | _ => none
  let refused : Json :=
    .obj [("patch", .null), ("result", .null), ("inverse", .null), ("undone", .null)]
  match staged with
  | none => some refused
  | some patch =>
    let base : FileState := match file with | none => .absent | some bytes => .present bytes
    match patch.apply base with
    | none => some refused
    | some result =>
      let inverse := patch.inverse
      match inverse.apply result with
      | none => none
      | some undone =>
        some <|
          .obj
            [ ("patch", encodePatch patch)
            , ("result", encodeFileState result)
            , ("inverse", encodePatch inverse)
            , ("undone", encodeFileState undone)
            ]

def patchCase (path : String) (file : Option Bytes) (request : Json) : String :=
  let outputs := (patchOutputs path file request).getD (.obj [])
  let fileJson := match file with | none => Json.null | some bytes => Json.str (toHex bytes)
  match outputs with
  | .obj fields =>
    jsonPrint <|
      .obj ([("path", .str path), ("file", fileJson), ("request", request)] ++ fields)
  | _ => "{}"

def replaySession (ops : List SessionOp) : Option Log :=
  ops.foldlM (init := Log.empty) fun log op => do
    let body ← decodeBody log.length op.kind op.body
    some (log.append { parent := none, body })

def sessionOutputs (ops : List Json) : Option (List (String × Json)) := do
  let decoded ← ops.mapM decodeSessionOp
  let log ← replaySession decoded
  some
    [ ("bytes", .str (toHex (sessionFile log decoded).toUTF8.toList))
    , ("paths", encodePaths log)
    , ("head", encodeId log.head)
    , ("undo", encodeId log.undo_target)
    ]

def sessionCase (ops : List Json) : String :=
  match sessionOutputs ops with
  | none => "{}"
  | some outputs => jsonPrint (.obj (("ops", .arr ops) :: outputs))

def widthRangeLine (range : ScalarRange) : String :=
  jsonPrint <|
    .obj [("start", .num range.start), ("stop", .num range.stop), ("width", .num range.width)]

def widthClusterLine (text : String) : String :=
  jsonPrint <| .obj [("text", .str text), ("width", .num (clusterWidth text))]

def goldenDiff : String :=
  let size := blankFrame 2 8
  let (hello, tHello) := paint size emptyTables 0 0 "hello" defaultStyle
  let (hallo, tHallo) := paint hello tHello 0 0 "hallo" defaultStyle
  let (cjk, tCjk) := paint size emptyTables 0 0 "中a" defaultStyle
  let (emoji, tEmoji) := paint size emptyTables 0 0 "😀x" defaultStyle
  let (comb, tComb) := paint size emptyTables 0 0 "é" defaultStyle
  let bold : Style := { fg := .default, bg := .default, attrs := boldBit }
  let (styled, tStyled) := paint hello tHello 0 0 "hello" bold
  let wide := blankFrame 3 10
  let (row0, t0) := paint wide emptyTables 0 0 "abcdefghij" defaultStyle
  let (row1, t1) := paint row0 t0 1 0 "klmnopqrst" defaultStyle
  let (scrolledPrev, tScroll) := paint row1 t1 2 0 "uvwxyz" defaultStyle
  let scrolledNext := scrolledGrid scrolledPrev { top := 0, bottom := 3, n := 1 }
  let (tailPrev, _) := paint (blankFrame 1 8) emptyTables 0 0 "abcdef" defaultStyle
  let (tailNext, tTail2) := paint (blankFrame 1 8) emptyTables 0 0 "ab" defaultStyle
  let last := blankFrame 1 4
  let (lastPrev, tLast) := paint last emptyTables 0 0 "abc" defaultStyle
  let (lastNext, tLast2) := paint lastPrev tLast 0 3 "d" defaultStyle
  let resized := blankFrame 2 6
  String.intercalate "\n"
    [ diffCase emptyTables size size home home none noSync false
    , diffCase tHello size hello home { row := 0, col := 5, visible := true } none noSync false
    , diffCase tHallo hello hallo home { row := 0, col := 5, visible := true } none noSync false
    , diffCase tCjk size cjk home home none noSync false
    , diffCase tEmoji size emoji home home none noSync false
    , diffCase tComb size comb home home none noSync false
    , diffCase tStyled hello styled home home none noSync false
    , diffCase tScroll scrolledPrev scrolledNext home home (some { top := 0, bottom := 3, n := 1 }) noSync false
    , diffCase tTail2 tailPrev tailNext home home none noSync false
    , diffCase tLast2 lastPrev lastNext home { row := 0, col := 3, visible := true } none noSync false
    , diffCase emptyTables size size home hidden none withSync false
    , diffCase emptyTables size resized home home none noSync true
    ] ++ "\n"

def writeReq (content : String) : Json :=
  .obj [("op", .str "write"), ("content", .str (toHex (utf8Bytes content)))]

def editReq (old new : String) (all : Bool) : Json :=
  .obj
    [ ("op", .str "edit")
    , ("old", .str (toHex (utf8Bytes old)))
    , ("new", .str (toHex (utf8Bytes new)))
    , ("all", .bool all)
    ]

def applyReq (patch : Patch) : Json :=
  .obj [("op", .str "apply"), ("patch", encodePatch patch)]

def goldenPatch : String :=
  String.intercalate "\n"
    [ patchCase "new.txt" none (writeReq "hello")
    , patchCase "a.txt" (some (utf8Bytes "hello")) (writeReq "hallo")
    , patchCase "a.txt" (some (utf8Bytes "hello")) (writeReq "hello")
    , patchCase "a.txt" (some (utf8Bytes "hello world")) (editReq "world" "there" false)
    , patchCase "a.txt" (some (utf8Bytes "aaa")) (editReq "aa" "b" true)
    , patchCase "a.txt" (some (utf8Bytes "aaa")) (editReq "aa" "b" false)
    , patchCase "a.txt" (some (utf8Bytes "hello")) (editReq "z" "y" false)
    , patchCase "bin" (some [0]) (editReq "a" "b" false)
    , patchCase "a.txt" (some (utf8Bytes "hello")) (applyReq helloPatch)
    , patchCase "a.txt" (some (utf8Bytes "hello!")) (applyReq helloPatch)
    , patchCase "a.txt" none (applyReq helloPatch)
    ] ++ "\n"

def appendOp (kind : String) (body : List (String × Json)) : Json :=
  .obj [("t", .num 1767052800000), ("kind", .str kind), ("body", .obj body)]

def presentState (text : String) : Json :=
  .obj [("sha256", .str (toHex (sha256 (utf8Bytes text)))), ("len", .num (utf8Bytes text).length)]

/-- Creates `new.txt` with `hello`, or removes it again. -/
def helloIntent (reverts : Option Nat) : Json :=
  let (pre, post, change) :=
    if reverts.isNone then (.null, presentState "hello", "create")
    else (presentState "hello", .null, "remove")
  appendOp "intent"
    [ ("call", .str "c1")
    , ("patch",
        .obj
          [ ("path", .str "new.txt")
          , ("pre", pre)
          , ("post", post)
          , ("change", .obj [(change, .str "aGVsbG8=")])
          , ("made_dirs", .num 0)
          ])
    , ("reverts", encodeId reverts)
    ]

def commitOp (intent : Nat) (post : Json) : Json :=
  appendOp "commit" [("intent", .num intent), ("post", post), ("recovered", .bool false)]

def goldenSession : String :=
  let digest := .str (toHex (List.replicate 32 0))
  let forkOp (to : Nat) := appendOp "fork" [("to", .num to), ("name", .str "b1")]
  let headOp (to : Nat) := appendOp "head" [("to", .num to)]
  let root :=
    [ appendOp "session"
        [ ("schema", .str "hemoterm.session/1")
        , ("workspace", .str "/w")
        , ("prompt", .str "prompt/1")
        , ("build", .str "0")
        ]
    , appendOp "user" [("text", .str "say \"é\"\n\ta\\b")]
    , appendOp "assistant"
        [("message", .obj [("parts", .arr [])]), ("epoch", digest), ("interrupted", .bool false)]
    ]
  let edited := root ++ [helloIntent none, commitOp 3 (presentState "hello")]
  let undone := edited ++ [helloIntent (some 3), commitOp 5 .null]
  let others :=
    root ++
      [ appendOp "tool_call" [("call", .str "c1"), ("tool", .str "bash"), ("args", .obj [])]
      , appendOp "approval" [("call", .str "c1"), ("approved", .bool true), ("source", .str "user")]
      , appendOp "tool_result"
          [("call", .str "c1"), ("text", .str ""), ("is_error", .bool false), ("dropped", .num 7)]
      , appendOp "ext"
          [("name", .str "x"), ("action", .str "load"), ("manifest", digest), ("module", digest)]
      , appendOp "checkpoint"
          [("chain", digest), ("scheme", .str "s"), ("key", digest), ("signature", .str "")]
      , helloIntent none
      , appendOp "abort" [("intent", .num 8), ("reason", .str "conflict")]
      ]
  String.intercalate "\n"
    [ sessionCase root
    , sessionCase (root ++ [forkOp 0])
    , sessionCase (root ++ [headOp 0, headOp 1])
    , sessionCase edited
    , sessionCase undone
    , sessionCase (undone ++ [headOp 4])
    , sessionCase (root ++ [forkOp 9])
    , sessionCase others
    ] ++ "\n"

def goldenWidth : String :=
  let ranges := widthRanges.toList.map widthRangeLine
  let clusters :=
    [ "a", "中", "é", "́", "👨‍👩‍👧‍👦", "❤️‍🔥", "🇺🇸", "#️⃣", "1️⃣"
    , "👍🏻", "👩‍💻", "🏳️‍🌈", "👁️‍🗨️", "❤︎", "❤️", "각", "한"
    , "؀漢", "😀", "👍🏽", "🇯🇵", "👩‍❤️‍💋‍👨", "Ａ", "©", "©️", "\t"
    ].map widthClusterLine
  String.intercalate "\n" (ranges ++ clusters) ++ "\n"

def goldenFiles : List (String × String) :=
  [ ("diff.jsonl", goldenDiff)
  , ("patch.jsonl", goldenPatch)
  , ("session.jsonl", goldenSession)
  , ("width.jsonl", goldenWidth)
  ]

def parseDiffCase (value : Json) :
    Option (Tables × Grid × Grid × Cursor × Cursor × Option Scroll × Caps × Bool × String) := do
  let tables ← (jsonField value "tables").bind decodeTables
  let prev ← (jsonField value "prev").bind decodeGrid
  let next ← (jsonField value "next").bind decodeGrid
  let cur ← (jsonField value "cur").bind decodeCursor
  let cur2 ← (jsonField value "cur2").bind decodeCursor
  let hint ← (jsonField value "hint").bind decodeHint
  let caps ← (jsonField value "caps").bind decodeCaps
  let fresh ← jsonBoolField value "fresh"
  let bytes ← jsonStrField value "bytes"
  some (tables, prev, next, cur, cur2, hint, caps, fresh, bytes)

def checkDiffLine (lineNo : Nat) (value : Json) : CheckOutcome :=
  match parseDiffCase value with
  | none => .invalid lineNo "diff case"
  | some (tables, prev, next, cur, cur2, hint, caps, fresh, bytes) =>
    let got := toHex (charsUtf8 (emit tables prev next cur cur2 hint caps fresh))
    if got = bytes then .ok else .mismatch lineNo "diff bytes"

def checkPatchLine (lineNo : Nat) (value : Json) : CheckOutcome :=
  match jsonStrField value "path", jsonField value "file", jsonField value "request" with
  | some path, some fileJson, some request =>
    let file :=
      match fileJson with
      | .null => some none
      | .str hex => (fromHex hex).map some
      | _ => none
    match file with
    | none => .invalid lineNo "patch file"
    | some file =>
      match patchOutputs path file request with
      | none => .invalid lineNo "patch request"
      | some outputs =>
        let same :=
          jsonField value "patch" == jsonField outputs "patch" &&
            jsonField value "result" == jsonField outputs "result" &&
            jsonField value "inverse" == jsonField outputs "inverse" &&
            jsonField value "undone" == jsonField outputs "undone"
        if same then .ok else .mismatch lineNo "patch outputs"
  | _, _, _ => .invalid lineNo "patch case"

def checkSessionLine (lineNo : Nat) (value : Json) : CheckOutcome :=
  match (jsonField value "ops").bind jsonArr with
  | none => .invalid lineNo "session ops"
  | some ops =>
    match sessionOutputs ops with
    | none => .invalid lineNo "session replay"
    | some outputs =>
      match outputs.find? fun (key, want) => jsonField value key != some want with
      | none => .ok
      | some (key, _) => .mismatch lineNo s!"session {key}"

def rangeWidthsOk (start stop width : Nat) : Bool :=
  (List.range (stop - start + 1)).all fun offset =>
    scalarWidthNat (start + offset) = width

def checkWidthLine (lineNo : Nat) (value : Json) : CheckOutcome :=
  match jsonStrField value "text", jsonNatField value "width" with
  | some text, some width =>
    if clusterWidth text = width then .ok else .mismatch lineNo "cluster width"
  | _, _ =>
    match jsonNatField value "start", jsonNatField value "stop", jsonNatField value "width" with
    | some start, some stop, some width =>
      if start ≤ stop && stop ≤ 0x10FFFF && rangeWidthsOk start stop width then .ok
      else if start ≤ stop && stop ≤ 0x10FFFF then .mismatch lineNo "scalar width"
      else .invalid lineNo "width range"
    | _, _, _ => .invalid lineNo "width case"

def checkKindLine (kind : String) (lineNo : Nat) (line : String) : CheckOutcome :=
  match jsonParse line with
  | none => .invalid lineNo "json"
  | some value =>
    match kind with
    | "diff" => checkDiffLine lineNo value
    | "patch" => checkPatchLine lineNo value
    | "session" => checkSessionLine lineNo value
    | "width" => checkWidthLine lineNo value
    | _ => .invalid lineNo "kind"

def checkLines (kind : String) : Nat → List String → CheckOutcome
  | _, [] => .ok
  | lineNo, line :: rest =>
    if line.isEmpty then checkLines kind (lineNo + 1) rest
    else
      match checkKindLine kind lineNo line with
      | .ok => checkLines kind (lineNo + 1) rest
      | other => other

def checkText (kind : String) (text : String) : CheckOutcome :=
  if kind ≠ "diff" && kind ≠ "patch" && kind ≠ "session" && kind ≠ "width" then
    .invalid 0 "kind"
  else
    checkLines kind 1 (text.splitOn "\n")

end Hemoterm
