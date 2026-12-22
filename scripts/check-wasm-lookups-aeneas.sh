#!/usr/bin/env bash
# Check WebAssembly relocation and string lookups in both overflow modes.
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
project="$root/scripts/extract-aeneas-wasm-lookups.py"
catalog="$root/scripts/wasm-lookups-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    local module=$1 name=${1^}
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

# These modules depend on the standard library alone. Every generated
# import, including transitive ones, is rebuilt in the case directory.
proofs OverflowMode WasmCut WasmPrevious

cases() {
    case "$1" in
        overlap) echo FieldCases ;;
        pieces) echo PieceCases ;;
        *) return 1 ;;
    esac
}

check_fault() (
    local id=$1 module=$2 clean=$3 wrong=$4 proof target lines examples
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$out:$libs"
    python3 "$project" --case "$id"
    translate "$module"
    examples=$(cases "$module")
    cp "$src/$examples.lean" Counterexample.lean
    echo "open Wasm.$examples" >> Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        MapThreshold|MapDuplicates)
            proofs FieldWindow FieldProbe FieldScan
            proof=FieldPolicy; target=counts ;;
        MapTouch|MapGap) proofs FieldWindow; proof=FieldProbe; target=test ;;
        MapWindow|MapEnd) proofs FieldWindow FieldProbe; proof=FieldScan; target=indexed ;;
        PieceKey) proof=PieceSearch; target=search ;;
        PieceEdge|PiecePrev|PieceDelta|PiecePool|PieceTarget|PieceSlot|PieceMissing)
            proofs PieceSearch; proof=PieceAddress; target=selected ;;
        *) echo "Unexpected lookup case $id" >&2; exit 1 ;;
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
    local id module before after clean wrong
    while IFS=$'\t' read -r id module before after clean wrong; do
        check_fault "$id" "$module" "$clean" "$wrong"
    done < <(lane_rows "$catalog" "$1")
)

check_mode() (
    local mode=$1 module theorem examples
    mkdir "$mode"
    cd "$mode"
    export LEAN_PATH="$PWD:$out:$libs"
    for module in overlap pieces; do
        python3 "$project" --module "$module"
        translate "$module"
        examples=$(cases "$module")
        cp "$src/$examples.lean" Baseline.lean
        echo "open Wasm.$examples" >> Baseline.lean
        awk -F '\t' -v m="$module" '$2 == m { print "#guard " $1 " == " $5 }' "$catalog" >> Baseline.lean
        "$lean" -DwarningAsError=true Baseline.lean
    done
    proofs FieldWindow FieldProbe FieldScan FieldPolicy FieldDispatch PieceSearch PieceAddress PieceLayout
    for theorem in Cut.{halves,lower,partition,lastEntry,prior} \
        Overlap.{origin,bound,covered,entries,test,equivalent,indexed,counts,policy,distinct,exactMap,dispatch} \
        Piece.{locate,read,ordered,search,miss,selected,narrow,last,boundary}
    do
        grep -hF "'Wasm.$theorem' " "$out/audit.log" audit.log |
            grep -Eq '(does not depend on any axioms|depends on axioms: \[propext(, (Classical[.]choice, )?Quot[.]sound)?\])$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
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
