#!/usr/bin/env bash
# Standalone proofs, native replays and extracted Rust share Lean modules.
# Check both the selected compiler and (for translations) the fork pin.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
pin=$(cat "$root/lean-toolchain")
if [[ -n ${1:-} && $(cat "$1") != "$pin" ]]; then
    echo "Expected $pin in $1" >&2
    exit 1
fi
version=$(lean --version)
if [[ $version != *"version ${pin#leanprover/lean4:v},"* ]]; then
    echo "Expected $pin, found $version" >&2
    exit 1
fi
echo "$version"
