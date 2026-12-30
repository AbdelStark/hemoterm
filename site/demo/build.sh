#!/bin/sh
# Builds site/demo/out/renderer-prototype.wasm from docs/spec/evidence/renderer and the files next to this script.
# Needs the pinned Blood, a Clang with the wasm32 backend and a matching wasm-ld.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/renderer" "$work/demo"
cp "$root/docs/spec/evidence/renderer/diff.blood" "$work/renderer"
# The tests of the prototype need two more packages. The page does not.
grep -v 'test_deps:' "$root/docs/spec/evidence/renderer/package.blood" > "$work/renderer/package.blood"
cp "$root/site/demo/"*.blood "$work/demo"
toolchain=$(sed -n 's/.*toolchain: *"\(.*\)".*/\1/p' "$root/workspace.blood")
printf 'Workspace { members: ["renderer", "demo"], toolchain: "%s" }\n' "$toolchain" > "$work/workspace.blood"
mkdir -p "$root/site/demo/out"
cd "$work"
blood pkg lock
blood build hemoterm_site --target wasm32-unknown-unknown --emit cdylib --release -o "$root/site/demo/out/renderer-prototype.wasm"
