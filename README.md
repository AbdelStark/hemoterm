<h1>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="branding/logo/lockup-dark.svg">
    <img src="branding/logo/lockup-light.svg" alt="hemoterm" height="64">
  </picture>
</h1>

A terminal interface and a small coding agent, written in Blood.

[Website and documentation](https://abdelstark.github.io/hemoterm/)

The specification is in [SPEC.md](SPEC.md). The work is tracked in [docs/roadmap/IMPLEMENTATION.md](docs/roadmap/IMPLEMENTATION.md).

## Setup

This repository pins Blood 0.0.28. Install that compiler, then let the workspace pin select it:

```sh
blood toolchain install 0.0.28
blood check
blood lint
blood test
node parity/refused.mjs
```

`BLOOD_TOOLCHAIN=0.0.28` selects the same compiler if a default toolchain is already installed.

Core packages declare `caps: []`. A core function that provides `std.sys.SystemStdio` or `std.Unsafe` is refused with `service_wiring`.

## License

[Apache License 2.0](LICENSE). [NOTICE](NOTICE) lists the third-party material.
