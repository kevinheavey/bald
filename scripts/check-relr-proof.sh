#!/usr/bin/env bash
# Lean 4.12.0 with its bundled standard library, plus the workspace Rust compiler.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out"
(
    cd verification
    lean -DwarningAsError=true -o "$out/RelrCodec.olean" RelrCodec.lean
    lean -DwarningAsError=true -o "$out/RelrHistory.olean" RelrHistory.lean
)
rustc --crate-name bald_elf_relr --edition=2021 --crate-type=rlib crates/bald-elf-relr/src/lib.rs --out-dir "$out"
rustc --edition=2021 verification/relr_cases.rs --extern bald_elf_relr="$out/libbald_elf_relr.rlib" -o "$out/cases"
"$out/cases" | lean -DwarningAsError=true --run verification/RelrCheck.lean
