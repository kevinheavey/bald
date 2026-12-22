#!/usr/bin/env bash
# Check WebAssembly stable segment ranks in both overflow modes.
set -euo pipefail
if (( $# != 1 )); then
    echo "usage: $0 PATH_TO_BUILT_AENEAS_FORK" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
source "$root/scripts/aeneas-fault-lanes.sh"
fork=$(cd "$1" && pwd)
pin=$(sed -n 's/^pin=//p' "$root/scripts/check-relr-aeneas.sh")
if [[ $(git -C "$fork" rev-parse HEAD) != "$pin" ||
      $(git -C "$fork/charon" rev-parse HEAD) != "$(tail -1 "$fork/charon-pin")" ]]; then
    echo "Expected kevinheavey/aeneas at $pin and its pinned Charon" >&2
    exit 1
fi

cd "$fork/backends/lean"
unset LEAN_PATH
"$root/scripts/check-lean-version.sh" "$PWD/lean-toolchain"
libs=$(lake env printenv LEAN_PATH)
lean="$(lean --print-prefix)/bin/lean"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
cd "$out"
export LEAN_PATH="$out:$libs"
src="$root/verification/aeneas"
project="$root/scripts/extract-aeneas-wasm-order.py"
catalog="$root/scripts/wasm-order-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    local module=counting name=Counting
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --dest-file "$PWD/$module.llbc" -- --crate-name "$module" --crate-type lib --edition 2024 \
        -C overflow-checks="$mode" -A dead_code "$module.rs"
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -all-computable -abort-on-error -no-progress-bar "$module.llbc"
    if grep -nE '^(axiom|opaque)([[:space:]]|$)|\bsorry\b' "$name.lean"; then
        echo "Unexpected external declaration in $name" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o "$name.olean" "$name.lean"
}

proofs() {
    local mod
    for mod in "$@"; do cp "$src/$mod.lean" .; done
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --log audit.log \
        --flag=-DwarningAsError=true "$@"
}

# Only the mathematics and library lemmas are shared between runs.
proofs WasmCut OverflowMode StableRank StableSlot StableOutput StableBins StableIter StableWrite

check_fault() (
    local id=$1 clean=$2 wrong=$3 proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$out:$libs"
    python3 "$project" --case "$id"
    translate
    cp "$src/StableCases.lean" Counterexample.lean
    echo "open Wasm.StableCases" >> Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        RankSeed|RankKey|RankWhen)
            proofs StableCounts StablePrefix StableScatter
            proof=StableOrder; target=order
            if [[ $id == RankKey ]]; then target=check; fi ;;
        RankBucket|RankCount) proof=StableCounts; target=tally ;;
        RankPrefix|RankTotal) proof=StablePrefix; target=offset ;;
        RankSlot|RankStore|RankId|RankAdvance)
            proofs StableCounts; proof=StableScatter; target=scatterOne ;;
        *) echo "Unexpected counting order case $id" >&2; exit 1 ;;
    esac
    cp "$src/$proof.lean" .
    lines=$(sed -nE "/^theorem $target /,/^$/=" "$proof.lean" | paste -sd '|' -)
    if [[ -z $lines ]] || "$lean" "$proof.lean" > rejection.log 2>&1 ||
       ! grep -Eq "^$proof\.lean:($lines):[0-9]+: error" rejection.log; then
        cat rejection.log >&2
        echo "Expected $id to invalidate $proof.$target" >&2
        exit 1
    fi
    echo "Rejected $id in $proof.$target (overflow-checks=$mode)"
)

fault_lane() (
    local id before after clean wrong
    while IFS=$'\t' read -r id before after clean wrong; do
        check_fault "$id" "$clean" "$wrong"
    done < <(lane_rows "$catalog" "$1")
)

check_mode() (
    local mode=$1 theorem
    mkdir "$mode"
    cd "$mode"
    export LEAN_PATH="$PWD:$out:$libs"
    python3 "$project"
    translate
    proofs StableCounts StablePrefix StableScatter StableOrder
    for theorem in next bounded climbing interval inside pieces before bounds room ordered distinct priority fixed \
        extend identity permutation unique relative empty read write grow bump range32 cast32 initial stop advance \
        current reserve store tally counts histogram offset offsets starts scatterOne scatter complete check order stable
    do
        grep -hF "'Wasm.Stable.$theorem' " "$out/audit.log" audit.log |
            grep -Eq '(does not depend on any axioms|depends on axioms: \[propext(, (Classical[.]choice, )?Quot[.]sound)?\])$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/StableCases.lean" Baseline.lean
    echo "open Wasm.StableCases" >> Baseline.lean
    awk -F '\t' 'NR > 1 { print "#guard " $1 " == " $4 }' "$catalog" >> Baseline.lean
    cat >> Baseline.lean <<'LEAN'
#guard lastBin == some [2,5,4,3,0,1]
#guard Wasm.StableCases.empty == some []
LEAN
    "$lean" -DwarningAsError=true Baseline.lean
    run_fault_lanes fault_lane
)

check_mode yes &
checked=$!
check_mode no &
unchecked=$!
status=0
wait "$checked" || status=$?
wait "$unchecked" || status=$?
exit "$status"
