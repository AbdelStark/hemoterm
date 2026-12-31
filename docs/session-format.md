# Session format

`hemoterm.session/1` is the log of one session as JSON Lines. [RFC-0008](rfcs/RFC-0008-session-tree-and-log.md) has the design and the reasons. This page lists every field. The reader and the writer are in `session/line.blood`.

## Line

```json
{"id":3,"parent":2,"t":1767052800000,"kind":"tool_call","body":{"call":"c1","tool":"edit","args":{}},"chain":"<64 hex>"}
```

| Key | Value |
|---|---|
| `id` | Line number in the file, from 0 |
| `parent` | An earlier `id`, or `null` for the first line |
| `t` | Unix time in milliseconds |
| `kind`, `body` | See below |
| `chain` | SHA-256 over the chain value of the line before (32 bytes, zeros for the first line) and the bytes of this line up to and including the comma before `"chain"` |

Each line ends with a newline byte. There is exactly one valid text for a record: keys in the order shown, no spaces between tokens, and the shortest JSON escapes. A reader refuses any other text, an unknown key and an unknown `kind`.

Digests are 64 lowercase hex digits. File content and signatures are base64 with padding.

## Kinds

| Kind | Body keys, in order |
|---|---|
| `session` | `schema`, `workspace` (path), `prompt` (version), `build` (id) |
| `user` | `text` |
| `assistant` | `message` (JSON), `epoch` (digest), `interrupted` (boolean) |
| `tool_call` | `call`, `tool`, `args` (JSON) |
| `approval` | `call`, `approved` (boolean), `source` |
| `intent` | `call`, `patch`, `reverts` (id of an `intent`, or `null`) |
| `commit` | `intent` (id), `post` (state), `recovered` (boolean) |
| `abort` | `intent` (id), `reason` |
| `tool_result` | `call`, `text`, `is_error` (boolean), `dropped` (bytes) |
| `head` | `to` (id) |
| `fork` | `to` (id), `name` |
| `ext` | `name`, `action`, `manifest` (digest), `module` (digest) |
| `checkpoint` | `chain` (digest), `scheme`, `key` (digest), `signature` |

`message` and `args` hold JSON from a model. It is stored without spaces between tokens and otherwise unchanged, so its numbers keep their text. If `args` is not valid JSON, it is stored as a string.

## Message

```json
{"parts":[{"text":"On it."},{"call":"c1","tool":"edit","args":"{\"path\":\"a\"}"},{"wire":"messages","opaque":"{\"signature\":\"..\"}"}],"model":"main/model-a","usage":{"input":812,"output":40},"stop":"tool_use"}
```

| Key | Value |
|---|---|
| `parts` | In the order of the reply: `text`; a tool call with `call`, `tool` and `args`; or data that the provider wants back, with its format `wire` and `opaque` |
| `model` | Provider name and model id |
| `usage` | Tokens, as the provider counts them |
| `stop` | `end_turn`, `tool_use`, `max_tokens`, `context_full`, `refused`, `other`, or `null` if the reply was interrupted |

Here `args` and `opaque` are strings, so that they go back to the provider byte for byte.

## Patch

```json
{"path":"src/a.blood","pre":{"sha256":"<64 hex>","len":812},"post":{"sha256":"<64 hex>","len":812},"change":{"edit":[{"skip":40,"old":"b25l","new":"dHdv"}]},"made_dirs":0}
```

| Key | Value |
|---|---|
| `path` | Relative to the workspace, separated by `/` |
| `pre`, `post` | The file before and after: digest and length, or `null` if there is no file |
| `change` | One of `{"create":<content>}`, `{"remove":<content>}` and `{"edit":[...]}` |
| `made_dirs` | How many directories were created for the file |

In an edit, `skip` counts the unchanged bytes since the end of the previous splice.

## Check a file by hand

The chain finds accidental damage. It does not prove who wrote the file, because anyone who can write it can compute the chain again.

```sh
python3 - session.jsonl <<'PY'
import hashlib, sys
chain = bytes(32)
for number, line in enumerate(open(sys.argv[1], "rb"), 1):
    head, value = line[:-76], line[-67:-3].decode()
    chain = hashlib.sha256(chain + head).digest()
    if chain.hex() != value:
        sys.exit(f"line {number}: the chain does not match")
print("ok")
PY
```
