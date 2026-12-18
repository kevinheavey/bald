#!/usr/bin/env bash
# Compare production allocator traces with Lean, including the boundary cases
# that distinguish each change below. LEAN_PATH points at the standalone proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
src=crates/bald-elf-replace-spans/src
rustc --edition=2024 --crate-type=rlib --crate-name bald_arithmetic \
    crates/bald-arithmetic/src/lib.rs --out-dir "$work"

observe() {
    rustc --edition=2024 --crate-name bald_elf_replace_spans --crate-type=rlib \
        --extern "bald_arithmetic=$work/libbald_arithmetic.rlib" --out-dir "$work" "$1/lib.rs"
    rustc --edition=2024 verification/link_allocation_probe.rs -L "dependency=$work" \
        --extern "bald_elf_replace_spans=$work/libbald_elf_replace_spans.rlib" -o "$work/native"
    "$work/native"
}

observe "$src" >"$work/baseline"
lean -DwarningAsError=true --run verification/LinkAllocationReplay.lean <"$work/baseline"

mutate() {
    cp "$src"/{lib,cursor}.rs "$work/"
    sed -i "$2" "$work/$1"
    observe "$work" >"$work/mutant"
    if cmp -s "$work/baseline" "$work/mutant"; then
        echo "Ineffective allocator mutation $2" >&2
        exit 1
    fi
    if lean -DwarningAsError=true --run verification/LinkAllocationReplay.lean \
            <"$work/mutant" >"$work/log" 2>&1; then
        echo "Lean accepted allocator mutation $2" >&2
        exit 1
    fi
    grep -Fq "expected take " "$work/log" || { cat "$work/log" >&2; exit 1; }
}
mutate lib.rs 's/\.take(64)/.take(65)/'
mutate lib.rs 's/tail.size >= 16/tail.size >= 17/'
mutate lib.rs 's/room.size >= size/room.size > size/'
mutate cursor.rs 's/next <= self.end/next < self.end/'
echo "Rejected four allocator mutations."
