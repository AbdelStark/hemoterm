# Providers

A provider is a server that runs a model. [RFC-0011](rfcs/RFC-0011-model-providers.md) has the design and the reasons. The code is in `host/http.blood` and `agent/wire.blood`. No command uses it yet, and it was not tried with a real key.

## What a provider needs

| Field | Meaning |
|---|---|
| `name` | The first part of a model name such as `main/model-a` |
| `wire` | The format that the server speaks, `messages` or `chat` |
| `base_url` | Where the server is |
| `key_env` | The environment variable with the key. Leave it out for a server without keys |

hemoterm adds the rest of the address:

| `wire` | Request | `base_url`, for example | Key header |
|---|---|---|---|
| `messages` | `{base_url}/v1/messages` | `https://api.example.com` | `x-api-key` |
| `chat` | `{base_url}/chat/completions` | `https://api.example.com/v1`, or `http://localhost:8080/v1` | `authorization: Bearer` |

## The key

The key is read from the environment and never from a file of hemoterm. It goes into the header of the request and nowhere else. If a server repeats the key in an error, hemoterm shows `[key]` instead. Commands of the model do not get the variable.

A redirect is an error, because following it could send the key to another server.

## TLS

The address has to start with `https`. Only `localhost`, `127.0.0.0/8` and `::1` can use `http`, so that a server on your own machine works.

The TLS library comes with the compiler. It has not been audited, and its authors advise against production use. hemoterm says so once, before the first request. If this matters to you, run a proxy that you trust on your own machine, and let `base_url` point to it with `http`.

TLS 1.3 is required. A server that offers only TLS 1.2 counts as a connection that failed.

## When something goes wrong

| What happened | What hemoterm does |
|---|---|
| The variable is not set, or the address is not allowed | Says so. Nothing is sent |
| Status 401 or 403 | Stops, and shows what the server said |
| Status 402, or 429 with a code for a spending limit | Stops |
| Status 429, 408, 409, or 500 and above | Tries again, up to 4 times, and waits as long as `retry-after` says, but at most 60 seconds. `x-should-retry: false` stops this |
| No connection after 10 seconds, or no byte for 120 seconds | Tries again, if nothing of the reply arrived yet |
| The connection breaks in the middle of a reply | Keeps what arrived and stops. A second try would show the text twice |
| Any other status | Stops, and shows what the server said |

You can cancel at any time. The connection closes within a second. A name lookup cannot be interrupted, but nothing waits for it, except the end of hemoterm.
