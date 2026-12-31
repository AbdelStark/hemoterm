# 02 Public API

## Surfaces

| Surface | Users | Stability in 0.x |
|---|---|---|
| Command line, exit codes | People, scripts | Stable within a minor version |
| Headless events `hemoterm.events/1` | Scripts | Versioned by schema |
| Configuration, policy, extension and scenario files | People, tools | Versioned by schema |
| Session and trace files | Tools | Versioned by schema |
| Extension guest contract | Extension authors | Versioned with the extension manifest |
| Share links | Everyone | A link stays valid for one minor version |
| Blood packages `tui`, `tx`, `session`, `agent` | Blood programmers | May change in any minor version, with a changelog entry |
| `hemoterm.wasm` exports | Our site | `ht_abi()`; not supported for others |

## Command line

Commands, options and exit codes are defined in [RFC-0016](../rfcs/RFC-0016-cli-and-native-host.md#commands). Slash commands and keys are defined in [RFC-0005](../rfcs/RFC-0005-input-and-commands.md). The headless contract in short:

```console
$ hemoterm run --json --approve policy --policy ci.json -p "bump the version to 1.2.0"
{"type":"start","t":0,"schema":"hemoterm.events/1","session":"20261230T101500Z-1f2e3d4c","model":"main/model-a"}
{"type":"tool_call","t":812,"call":"c1","tool":"edit","args":{"path":"VERSION","old":"1.1.9","new":"1.2.0"}}
{"type":"approval","t":812,"call":"c1","approved":true,"source":"policy:0"}
{"type":"tool_result","t":840,"call":"c1","error":false,"text":"VERSION: +1 -1"}
{"type":"end","t":1630,"reason":"end_turn","session":"20261230T101500Z-1f2e3d4c"}
```

`t` is milliseconds since start.

## Blood packages

The core can be used without the CLI. This is the smallest use of the renderer:

```blood
let out: Vec<u8> = Vec.new()
r.frame(move grid, Cursor { row: 0, col: 0, visible: true }, .None, TermCaps { sync: false }, mut out)
Render.present(out.view_of())
```

Rules for public items:

1. Every item is `pub` or `priv`, never the default. Gate G-VIS checks this.
2. Signatures equal those in the RFCs and [03-data-model](03-data-model.md). A change starts there.
3. Linear types have private fields. The functions that create and consume them are named in the RFC.
4. Every public function has a comment that states its failure behaviour. `blood lint` warnings are errors.
5. Errors are enums from [04-error-model](04-error-model.md), never strings.

## Services as extension points

Someone who embeds the core provides layers for `LlmStream`, `ToolExec`, `SessionLog`, `Approval` and `Render`. Each layer must keep these contracts:

| Service | Contract |
|---|---|
| `LlmStream` | `poll` returns at once; after `open`, exactly one `Done` or `Failed` |
| `ToolExec` | `stage` writes nothing; `commit` leaves old or new bytes; `reap` leaves no process of the group |
| `SessionLog` | Ids are consecutive; a returned `Sync` append is durable |
| `Approval` | Has no side effects; the same request gives the same verdict within a session, except for the session allow list |
| `Render` | Bytes are written in order and completely, or the layer reports failure at the next step through `Event.Quit`. `ready` is true once all of them are written |

A conformance suite in `agent` runs these checks against any set of layers. The in-memory, scripted and native layers all pass it.

## Versioning

See [09-release-and-versioning](09-release-and-versioning.md).
