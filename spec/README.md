# spec

Lean 4.37.0 package for the hemoterm model. It has no dependencies.

```sh
cd spec
lake build
node check.mjs
```

`lean-toolchain` selects 4.37.0 when elan is installed. CI installs the same release with `tools/install-lean.sh` and checks the archive against `tools/downloads.sha256`.

## Width table

`data/width.tsv` holds Unicode 18.0.0 scalar widths. `Hemoterm.Width` reads that file, `data/pict.tsv`, `data/prepend.tsv` and `data/extend.tsv` at build time. Ambiguous-width characters are narrow.

Regenerate the tables from the pinned Unicode data files:

```sh
node spec/data/generate.mjs
```

The generator downloads each source into `spec/data/.ucd`, checks the SHA-256 recorded in `spec/data/UNICODE`, and rewrites the `.tsv` files.
