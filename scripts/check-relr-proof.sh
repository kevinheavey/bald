#!/usr/bin/env bash
# Lean 4.12.0 with its bundled standard library, plus the workspace Rust compiler.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ -n "${1:-}" && "$1" != --images ]]; then
    echo "usage: $0 [--images]" >&2
    exit 2
fi
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out"
(
    cd verification
    for module in RelrCodec RelrHistory RelrScan RelrRefinement RelrDecisions RelrOrder \
        RelrConvergence RelrStore RelrMapping RelrFileHistory RelrMappedHistory RelrDirectory RelrEndToEnd \
        RelrMixed RelrElf RelrChecked RelrComparison; do
        lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
    done
)
rustc --crate-name bald_elf_relr --edition=2021 --crate-type=rlib crates/bald-elf-relr/src/lib.rs --out-dir "$out"
rustc --edition=2021 verification/relr_cases.rs --extern bald_elf_relr="$out/libbald_elf_relr.rlib" -o "$out/cases"
"$out/cases" | lean -DwarningAsError=true --run verification/RelrCheck.lean
# The trace records the actual section writer, settlement and rewrite
# outcomes. Lean advances its own state from the requests alone.
RELR_TRACE="$out/trace" RELR_WRITES="$out/writes" RELR_FILE_HISTORY="$out/file-history" \
    cargo test --locked -p bald-output-dyn-relocs --test relr_trace --test relr_writes \
    --test relr_file_history -- --ignored
cargo test --locked -p bald-output-dyn-relocs --test relr_publication
lean -DwarningAsError=true --run verification/RelrTrace.lean < "$out/trace"
lean -DwarningAsError=true --run verification/RelrWrites.lean < "$out/writes"
lean -DwarningAsError=true --run verification/RelrFileReplay.lean < "$out/file-history"

# Linux x86-64 integration. Build the exact linker under test. Run the
# freestanding PIE fixtures only on a filesystem supporting write leases.
if [[ "${1:-}" == --images ]]; then
    cargo build --locked -p bald-elf --no-default-features
    linker="${CARGO_TARGET_DIR:-target}/debug/bald-elf"
    for corpus in full stress; do
        dir="$out/$corpus"
        mkdir "$dir"
        states=38
        args=()
        if [[ $corpus == stress ]]; then
            states=6
            args=(--quick --stress)
        fi
        python3 verification/relr_images.py --linker "$linker" --out "$dir/images" "${args[@]}" \
            --gnu-manifest "$dir/gnu64" --gnu32-manifest "$dir/gnu32" \
            --elf32-manifest "$dir/elf32" > "$dir/elf64"
        for width in 32 64; do
            lean -DwarningAsError=true --run verification/RelrImages.lean \
                "$states" "$dir/elf$width" "$dir/gnu$width"
        done
    done
    python3 verification/relr_corrupt.py "$out/full/elf64" "$out/full/elf32"
fi
