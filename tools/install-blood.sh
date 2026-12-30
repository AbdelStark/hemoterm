#!/bin/sh
set -eu

version=0.0.28
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) platform=linux-x86_64 ;;
  Linux-aarch64) platform=linux-arm64 ;;
  Darwin-arm64) platform=macos-arm64 ;;
  *) echo "install-blood: no Blood release for $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac
archive=blood-$version-$platform.tar.gz

"$(dirname "$0")/fetch.sh" "https://github.com/anomalyco/blood/releases/download/v$version/$archive" "$1"
mkdir -p "$1/toolchain"
tar -xzf "$1/$archive" -C "$1/toolchain"
