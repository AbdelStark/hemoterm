# Parity fixtures

`parity/golden/{diff,patch,session,width}.jsonl` is written only by the Lean executable:

```sh
cd spec
lake exe hemoterm-spec golden --out ../parity/golden
lake exe hemoterm-spec check --kind diff < ../parity/golden/diff.jsonl
```

`golden --out DIR` writes the four files into `DIR`. Running it twice must produce equal files.

`check --kind KIND` reads JSON Lines on stdin. Each line holds the inputs and the output that Blood produced. Lean recomputes the output and compares. Exit code 0 means every line matched, 1 means the first mismatch, and 2 means the input was invalid. A mismatch is printed as `mismatch line N: ...`.

Random frames, patches and sessions:

```sh
node parity/run.mjs --kind golden
node parity/run.mjs --kind diff --cases 2000
node parity/run.mjs --kind golden --target wasm
node parity/run.mjs --kind diff --cases 2000 --target wasm
node parity/run.mjs --kind terminals --cases 2000
node parity/run.mjs --kind patch --cases 1000
node parity/run.mjs --kind patch --cases 1000 --target wasm
node parity/run.mjs --kind session --cases 200
node parity/run.mjs --kind session --cases 200 --target wasm
node parity/run.mjs --kind crash --cases 1000
```

The runner prints the seed. Repeat a failure with the same seed:

```sh
node parity/run.mjs --kind diff --cases 2000 --seed SEED
```

A mismatch prints the seed, the case, the first differing byte, the cell when the cursor is known, and the decoded operations around that byte. For a patch or a session it prints the seed, the case with its outputs, and the output that differs.

`--kind crash` runs sequences of changes on the file store and the log in memory. Operations crash or fail at random, and after each restart the file and the log have to agree. `blood test hemoterm.parity -k crash` also crashes 200 changes at every operation.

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
- If the request is refused, or if the patch does not apply to `file`, then `patch`, `result`, `inverse` and `undone` are `null`.
- A file state is `null` or hex bytes. A change is `{"create":HEX}`, `{"remove":HEX}`, or `{"edit":[...]}`.

## session

One session per line, as the list of its records.

```json
{"ops":[{"t":1767052800000,"kind":"user","body":{"text":"hi"}}],"bytes":"...","paths":[[0]],"head":0,"undo":null}
```

- An entry of `ops` is a record without `id`, `parent` and `chain`. `kind` and `body` are those of [the session format](../docs/session-format.md). Bodies hold no fractions, which the JSON reader of the model does not know.
- `bytes` is the UTF-8 session file. Lean chooses `id` and `parent`, prints the body again, and computes `chain`.
- `paths` lists the path of every record. Records that cannot be the head are `null`.
- `head` is the active head, or `null`.
- `undo` is the commit that an undo would revert, or `null`.

## width

A scalar range or a cluster:

```json
{"start":32,"stop":126,"width":1}
{"text":"😀","width":2}
```

A range line is equal only when every scalar from `start` through `stop` has that width. A cluster line compares `clusterWidth`.
