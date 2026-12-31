# Parity fixtures

`parity/golden/{diff,patch,session,width}.jsonl` is written only by the Lean executable:

```sh
cd spec
lake exe hemoterm-spec golden --out ../parity/golden
lake exe hemoterm-spec check --kind diff < ../parity/golden/diff.jsonl
```

`golden --out DIR` writes the four files into `DIR`. Running it twice must produce equal files.

`check --kind KIND` reads JSON Lines on stdin. Each line holds the inputs and the output that Blood produced. Lean recomputes the output and compares. Exit code 0 means every line matched, 1 means the first mismatch, and 2 means the input was invalid. A mismatch is printed as `mismatch line N: ...`.

Random frames:

```sh
node parity/run.mjs --kind golden
node parity/run.mjs --kind diff --cases 2000
node parity/run.mjs --kind golden --target wasm
node parity/run.mjs --kind diff --cases 2000 --target wasm
node parity/run.mjs --kind terminals --cases 2000
```

The runner prints the seed. Repeat a failure with the same seed:

```sh
node parity/run.mjs --kind diff --cases 2000 --seed SEED
```

A mismatch prints the seed, the case, the first differing byte, the cell when the cursor is known, and the decoded operations around that byte.

## Mutants

Each file in `parity/mutants/` is a small patch that plants one bug. The pull-request volume of some gate must find it:

```sh
node parity/mutants.mjs --area tui
node parity/mutants.mjs --changed origin/main
node parity/mutants.mjs
```

`--area` runs the mutants of one package. `--changed` runs those of the packages that differ from a revision, or all of them if a gate or the specification changed. The runner copies the tree, applies one patch, and prints the first gate that fails. A patch that nothing detects, that no longer applies, or that does not compile is an error.

To add a mutant, plant the bug in the source, save the patch, and restore the source:

```sh
git diff tui > parity/mutants/tui-NAME.patch
git checkout tui
```

A patch changes one package. If no gate finds it, first check that it can change the output at all. If it can, extend the generator or a test. Do not drop the patch.

## Case formats

JSON objects use the key order shown below, with no extra spaces. Byte strings are lowercase hex. `null` means absent.

## diff

One frame per line.

```json
{"tables":{"styles":[{"fg":"default","bg":"default","attrs":0}],"clusters":[]},"prev":{"rows":1,"cols":2,"cells":[[[32,0,1],[32,0,1]]]},"next":{"rows":1,"cols":2,"cells":[[[32,0,1],[32,0,1]]]},"cur":{"row":0,"col":0,"visible":true},"cur2":{"row":0,"col":0,"visible":true},"hint":null,"caps":{"sync":false},"fresh":false,"bytes":""}
```

- `tables.styles` holds `{fg, bg, attrs}`. A color is `"default"`, `{"i":N}`, or `{"rgb":[R,G,B]}`.
- `tables.clusters` holds interned multi-scalar glyphs.
- A cell is `[glyph, style, kind]`. Kind is `0` tail, `1` narrow, `2` lead.
- `hint` is `null` or `{top, bottom, n}`.
- `bytes` is the UTF-8 encoding of `emit`.

## patch

One staging request per line.

```json
{"path":"a.txt","file":"68656c6c6f","request":{"op":"write","content":"68616c6c6f"},"patch":{"path":"a.txt","pre":"68656c6c6f","post":"68616c6c6f","change":{"edit":[{"skip":1,"old":"65","new":"61"}]},"madeDirs":0},"result":"68616c6c6f","inverse":{"path":"a.txt","pre":"68616c6c6f","post":"68656c6c6f","change":{"edit":[{"skip":1,"old":"61","new":"65"}]},"madeDirs":0},"undone":"68656c6c6f"}
```

- `file` is `null` or the current bytes.
- `request.op` is `write` with `content`, `edit` with `old`, `new` and `all`, or `apply` with a full `patch`.
- A failed staging request sets `patch`, `result`, `inverse` and `undone` to `null`.
- A file state is `null` or hex bytes. A change is `{"create":HEX}`, `{"remove":HEX}`, or `{"edit":[...]}`.

## session

One sequence of appends, forks and head moves per line.

```json
{"ops":[{"op":"append","kind":"session","body":{}}],"bytes":"...","paths":[[0]],"head":0}
```

- `ops` entries are `{"op":"append","kind":KIND,"body":BODY}`, `{"op":"fork","to":N}`, or `{"op":"head","to":N}`.
- `bytes` is the UTF-8 session file. Each record is one canonical line:

```json
{"id":0,"parent":null,"kind":"session","body":{},"chain":"<64 hex>"}
```

Keys appear in that order. `chain` is SHA-256 of the previous chain value (32 zero bytes for the first line) followed by the bytes of this line up to and including the comma before `"chain"`. The Lean model has no timestamps, so golden lines omit `t`. Body fields follow the model: `intent` and `reverts`, `commit` and `recovered`, `abort` and `intent`, `head`/`fork` and `to`. Other kinds use `{}`.

- `paths` lists the path of every record. Control records are `null`.
- `head` is the active head, or `null`.

## width

A scalar range or a cluster:

```json
{"start":32,"stop":126,"width":1}
{"text":"😀","width":2}
```

A range line is equal only when every scalar from `start` through `stop` has that width. A cluster line compares `clusterWidth`.
