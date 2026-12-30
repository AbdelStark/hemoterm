# spec

Lean 4.37.0 package for the hemoterm model. It has no dependencies.

```sh
cd spec
lake build
node check.mjs
```

`lean-toolchain` selects 4.37.0 when elan is installed. CI installs the same release with `tools/install-lean.sh` and checks the archive against `tools/downloads.sha256`.
