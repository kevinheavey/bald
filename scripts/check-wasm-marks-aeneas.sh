#!/usr/bin/env bash
# Check WebAssembly worker bitmap construction, updates and publication.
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
project="$root/scripts/extract-aeneas-wasm-marks.py"
catalog="$root/scripts/wasm-marks-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --dest-file "$PWD/bitmap.llbc" -- --crate-name bitmap --crate-type lib --edition 2024 \
        -C overflow-checks="$mode" -C debug-assertions=no -A dead_code bitmap.rs
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -all-computable -abort-on-error -no-progress-bar bitmap.llbc
    if grep -nE '^(axiom|opaque)([[:space:]]|$)|\bsorry\b' Bitmap.lean; then
        echo "Unexpected external declaration in Bitmap" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o Bitmap.olean Bitmap.lean
}

proofs() {
    local mod
    for mod in "$@"; do cp "$src/$mod.lean" .; done
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --log audit.log \
        --flag=-DwarningAsError=true "$@"
}

# Only modules independent of the extraction can be shared. Each fault
# gets a new directory and a fresh build of every affected dependency.
common=(OverflowMode MarkHot MarkLow MarkPeel MarkMask MarkCard MarkColumns MarkGeometry
    MarkTable MarkLayout MarkRank MarkWrite MarkUpdate MarkArithmetic MarkAddress MarkSegment MarkIterator)
word=(MarkPush MarkSparse MarkRange)
batch=("${word[@]}" MarkWord MarkBatch)
finish=("${batch[@]}" MarkVisit MarkRows)
baseline=(MarkInit MarkInsert MarkQuery MarkHistory MarkReplies "${finish[@]}" MarkPublish MarkEnd)
proofs "${common[@]}"

check_fault() (
    local id=$1 clean=$2 wrong=$3 proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$out:$libs"
    python3 "$project" --case "$id"
    translate
    cp "$src/MarkCases.lean" Counterexample.lean
    echo "open Wasm.MarkCases" >> Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        BitWeight) proof=MarkInit; target=construct ;;
        BitIndex|BitMask|BitUpdate|BitCount|BitDuplicate) proof=MarkInsert; target=insert ;;
        BitQuery|BitEnd|BitRow) proof=MarkQuery; target=inspect ;;
        BitSparse|BitPeel) proof=MarkPush; target=emit ;;
        BitStart|BitRange|BitFull) proofs "${word[@]}"; proof=MarkWord; target=chosenRange ;;
        BitVisit) proofs "${batch[@]}"; proof=MarkVisit; target=visitRow ;;
        BitBudget) proofs "${finish[@]}"; proof=MarkPublish; target=materialize ;;
        *) echo "Unexpected bitmap case $id" >&2; exit 1 ;;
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
    local id file before after clean wrong
    while IFS=$'\t' read -r id file before after clean wrong; do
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
    proofs "${baseline[@]}"
    for theorem in Cover.bounds Cover.ordered Cover.unique Shape.fits Shape.word Target.cover Target.duplicate \
        Target.preserves Target.read Target.recount Target.update address amount atRank batch before behind \
        bit blockLength blockRead bounds capacity checkBit chosenRange cold construct countAppend decrement divide \
        drain emit endRows endWords exactLength extend finish fires hint history idempotent inPart increasing \
        increment indexOf insert inspect interval layout left length limits locate lower mark marked \
        materialize mem modify move offset once ones ordered peel picked projection publish query read \
        recompute remaining reply reserve retain returned right room round rowBound rowCalls rowLower \
        rowMatch sameCell sameGenerator sameOutput samePoint sameWord scalarFirst scalarOnes segment select \
        skip smaller sorted sparseCalls stopPush suffixRows suffixWords tailSet trueAt unchanged upperBound \
        validQuery visitRow window wordCalls writable
    do
        grep -hF "'Wasm.Marks.$theorem' " "$out/audit.log" audit.log |
            grep -Eq '(does not depend on any axioms|depends on axioms: \[propext(, (Classical[.]choice, )?Quot[.]sound)?\])$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/MarkCases.lean" Baseline.lean
    echo "open Wasm.MarkCases" >> Baseline.lean
    awk -F '\t' 'NR > 1 { print "#guard " $1 " == " $5 }' "$catalog" >> Baseline.lean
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
