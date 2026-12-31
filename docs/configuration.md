# Configuration

The configuration is one JSON file for each user. [RFC-0016](rfcs/RFC-0016-cli-and-native-host.md#configuration) has the design. The code is in `cli/config.blood`. The interactive command does not exist yet. `hemoterm` without arguments checks the file and prints the keys, and nothing uses the values.

## Where it is

`$XDG_CONFIG_HOME/hemoterm/config.json`, or `~/.config/hemoterm/config.json` if `XDG_CONFIG_HOME` is not set or not an absolute path. Without a file, hemoterm uses the defaults below.

No file in the workspace is read as configuration, because a cloned repository can come from anyone. If your own file is inside the workspace, for example because you started hemoterm in your home directory, hemoterm stops with an error. The model could change the file there.

## An example

```json
{
  "schema": "hemoterm.config/1",
  "providers": [
    {
      "name": "main",
      "wire": "messages",
      "base_url": "https://api.example.com",
      "key_env": "MAIN_API_KEY",
      "models": [{ "id": "model-a", "context_tokens": 200000, "max_output_tokens": 16000 }]
    },
    {
      "name": "local",
      "wire": "chat",
      "base_url": "http://localhost:8080/v1",
      "models": [{ "id": "model-b", "context_tokens": 32000, "max_output_tokens": 4000 }]
    }
  ],
  "default_model": "main/model-a",
  "approve": "ask"
}
```

## Fields

Only `schema` is required.

| Field | Default | Meaning |
|---|---|---|
| `schema` | none | Always `hemoterm.config/1` |
| `providers` | none | The servers and their models. [Providers](providers.md) explains `name`, `wire`, `base_url` and `key_env` |
| `providers[].models` | required | For each model `id`, `context_tokens` and `max_output_tokens`. All three are required |
| `default_model` | the first model | A model, written as `provider/model` |
| `approve` | `ask` | `ask`, `edits`, `all`, `deny` or `policy` |
| `policy` | none | Absolute path of a policy file. Required if `approve` is `policy` |
| `max_rounds` | 50 | The most model calls in one turn |
| `system_append` | empty | Text that is added to the instructions for the model |
| `bash.env_allow` | none | Variables that commands of the model get, although their names look like secrets |
| `ignore_dirs` | `.git`, `node_modules`, `target`, `dist`, `.venv`, `.lake` | Names of directories that the file picker skips. A list here replaces the default |
| `ext_secrets` | none | For extensions, an object from the name of a secret to the environment variable with its value |
| `signing_key` | none | Absolute path of the key that signs exported sessions |

Options on the command line will replace `default_model`, `approve` and `policy`. The same checks apply to them.

## Keys

A key never goes into this file. `key_env` and `ext_secrets` hold names of environment variables. A field called `key` or `api_key` is an error that says so, and no error message repeats a value from the file.

## Errors

A mistake stops hemoterm before it opens the interface, with exit code 2. The message has the code `HT701`, the file and the field:

```text
error[HT701]: /home/me/.config/hemoterm/config.json: `max_rounds` must be a whole number in range (line 4)
```

Unknown fields and repeated fields are errors too.
