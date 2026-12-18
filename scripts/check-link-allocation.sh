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

# Exercise the private compaction buffer as well as the public lookup.
# Adjacency changes the former without changing the latter.
lean -DwarningAsError=true --run verification/RelrPlannerProbe.lean >"$work/retired"
test "$(wc -l <"$work/retired")" = 4096
cp "$src/cursor.rs" "$work/"
spans() {
    sed "$1" "$src/lib.rs" >"$work/spans.rs"
    cat verification/relr_planner_probe.rs >>"$work/spans.rs"
    rustc --edition=2024 --extern "bald_arithmetic=$work/libbald_arithmetic.rlib" \
        -o "$work/spans" "$work/spans.rs"
    "$work/spans" >"$work/observed"
}
spans ''
cmp "$work/retired" "$work/observed"
for change in 's/saturating_sub(1) > self.last/saturating_sub(1) >= self.last/' \
        's/eligible(\&entries\[half\])/eligible(\&entries[0])/' \
        's/span.first <= address/span.first < address/' \
        's/span.last >= address/span.last > address/'; do
    spans "$change"
    if cmp -s "$work/retired" "$work/observed"; then
        echo "Ineffective span mutation $change" >&2
        exit 1
    fi
done
echo "Matched 4096 compacted span lists and 114688 lookups, rejected four Rust mutations."
