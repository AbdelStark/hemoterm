# Build it

There is no application to install. You can build the empty workspace, check the Lean model and run the prototypes.

## The workspace

You need Blood 0.0.28, which the workspace pins.

```sh
git clone https://github.com/AbdelStark/hemoterm
cd hemoterm
blood toolchain install 0.0.28
blood check
blood test
```

Then try the programs that must not compile. For example, a core function that writes to standard output is refused:

```sh
node parity/refused.mjs
```

## The model

You need Lean 4.37.0. With [elan](https://github.com/leanprover/elan) installed, the right version is selected for you.

```sh
cd spec
lake build
node check.mjs
```

The last command looks for unfinished proofs and unexpected axioms.

## The prototypes

They were written before the specification, to check its riskiest decisions. They are not the implementation.

```sh
cp -R docs/spec/evidence /tmp/evidence
cd /tmp/evidence
blood pkg lock
blood test grid
```

[Evidence](../../docs/spec/evidence/README.md) lists all of them with their results.

[Contributing](../../CONTRIBUTING.md) has the commands that CI runs.
