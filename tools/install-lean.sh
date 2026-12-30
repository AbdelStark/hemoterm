#!/bin/sh
set -eu

version=4.37.0
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) platform=linux ;;
  Linux-aarch64) platform=linux_aarch64 ;;
  Darwin-arm64) platform=darwin_aarch64 ;;
  *) echo "install-lean: no Lean release for $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac
archive=lean-$version-$platform.zip

"$(dirname "$0")/fetch.sh" "https://github.com/leanprover/lean4/releases/download/v$version/$archive" "$1"
rm -rf "$1/unpack" "$1/toolchain"
mkdir -p "$1/unpack"
unzip -q "$1/$archive" -d "$1/unpack"
mv "$1/unpack/lean-$version-$platform" "$1/toolchain"
rm -rf "$1/unpack"
