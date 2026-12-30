# hemoterm

hemoterm will be a terminal interface and a small coding agent, written in [Blood](https://github.com/anomalyco/blood). It has four tools: read, write, edit and bash.

> [!WARNING]
> There is no program to run yet. The specification is written, the workspace builds, and the packages for the interface and the agent are still empty. [Status](status.md) says what exists.

## Why

A coding agent edits files and runs commands on your machine. The parts that must not go wrong are small: which bytes reach the terminal, whether an edit is applied completely or not at all, whether history is kept, and what an extension may touch. hemoterm puts these parts into types and proofs.

- **Types.** The core declares what it needs, and the compiler refuses anything else. A pending edit is a value that cannot be forgotten.
- **Proofs.** A model in Lean 4 describes the renderer, the edits and the session. The Blood code will be compared with it.
- **Replay.** A session is determined by a scenario and a seed.

## Where to go

| You want to | Read |
|---|---|
| Try the renderer prototype | [The demo](demo.md) |
| Build the workspace and the model | [Build it](start.md) |
| Know how a frame becomes bytes | [The renderer](renderer.md) |
| Know how an edit is reversed | [Edits and undo](edits-and-undo.md) |
| Read the whole design | [Overview](../../docs/spec/00-overview.md) |
| Know what is not protected | [Security](../../docs/spec/06-security.md) |
