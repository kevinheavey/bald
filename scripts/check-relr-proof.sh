#!/usr/bin/env bash
# Lean 4.12.0 with its bundled standard library, plus the workspace Rust compiler.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out"
(
    cd verification
    for module in RelrCodec RelrHistory RelrScan RelrRefinement RelrDecisions RelrOrder; do
        lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
    done
)
rustc --crate-name bald_elf_relr --edition=2021 --crate-type=rlib crates/bald-elf-relr/src/lib.rs --out-dir "$out"
rustc --edition=2021 verification/relr_cases.rs --extern bald_elf_relr="$out/libbald_elf_relr.rlib" -o "$out/cases"
"$out/cases" | lean -DwarningAsError=true --run verification/RelrCheck.lean
# The trace records the actual section writer, settlement and rewrite
# outcomes. Lean advances its own state from the requests alone.
RELR_TRACE="$out/trace" cargo test --locked -p bald-output-dyn-relocs --test relr_trace -- --ignored
lean -DwarningAsError=true --run verification/RelrTrace.lean < "$out/trace"
