#!/usr/bin/env bash
# Recheck ELF history, relocation field and lookup validators with production arithmetic in
# both overflow modes. All writes, including mutations, stay in a temp dir.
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
project="$root/scripts/extract-aeneas-validators.py"
catalog="$root/scripts/validator-aeneas-mutations.tsv"

python3 "$project" --check
cp "$root/verification/RelrCodec.lean" "$src/RelrOctets.lean" .
"$lean" -DwarningAsError=true -o RelrCodec.olean RelrCodec.lean
"$lean" -DwarningAsError=true -o RelrOctets.olean RelrOctets.lean

translate() {
    local crate=$1 module=${1^}
    "$fork/charon/bin/charon" rustc --preset=aeneas --dest-file "$PWD/$crate.llbc" -- \
        --crate-name "$crate" --crate-type lib --edition 2024 -C overflow-checks="$mode" \
        -A dead_code "$crate.rs"
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -abort-on-error -no-progress-bar "$crate.llbc"
    if grep -nE '^(axiom|opaque) ' "$module.lean"; then
        echo "Unexpected external declaration in $module" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o "$module.olean" "$module.lean"
}

proofs() {
    local mod
    for mod in "$@"; do cp "$src/$mod.lean" .; done
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --log audit.log \
        --flag=-DwarningAsError=true "$@"
}

# A type or extraction failure alone is never evidence against the edit.
# Execute the changed code and require the catalogued wrong answer first.
check_fault() (
    local id=$1 clean=$2 wrong=$3 baseline=$PWD crate proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$out:$libs"
    crate=$(python3 "$project" --case "$id")
    translate "$crate"
    # Reuse only the other unmodified generated crates. Never import
    # any proof about the clean translation of the changed Rust.
    shopt -s nullglob
    for module in History Sections Calls Operands Buckets OverflowMode; do
        if [[ $module != "${crate^}" ]]; then
            ln -s "$baseline/$module."{olean*,ir*} .
        fi
    done
    cp "$src/ValidatorFaults.lean" Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        X28) proof=HistoryBounds; target=suffix ;;
        X29|X30)
            proofs HistoryBounds
            proof=HistoryTail
            if [[ $id == X29 ]]; then target=admission; else target=checked; fi ;;
        X31)
            proofs HistoryBounds
            proof=HistoryTemplate; target=outside ;;
        X32)
            proofs HistoryBounds HistoryTemplate HistoryTail HistorySlices
            proof=HistoryPreserve; target=preserved ;;
        X33) proof=HistoryBounds; target=gap ;;
        X34)
            proofs HistoryBounds HistoryTail HistorySlices HistorySections
            proof=HistoryRetired; target=explained ;;
        X35)
            proofs HistoryBounds HistoryTail HistorySlices HistorySections HistoryRetired
            proof=HistoryData; target=dataCheck ;;
        X36)
            proofs HistoryBounds
            proof=HistoryJump; target=approved ;;
        X133|X134|X135)
            proofs FieldArithmetic FieldWords FieldBytes
            proof=FieldDecode
            case "$id" in
                X133) target=pc32 ;;
                X134) target=abs32 ;;
                X135) target=full64 ;;
            esac ;;
        X136)
            proofs HistoryBounds
            proof=FieldSpans; target=span ;;
        X137)
            proofs FieldWords BucketBytes BucketRead BucketData BucketVisit
            proof=BucketFinish; target=sysvComplete ;;
        X138)
            proofs FieldWords BucketBytes BucketRead BucketData BucketProbes BucketAccess
            proof=BucketStep; target=probesA ;;
        *) echo "Unexpected validator case $id" >&2; exit 1 ;;
    esac
    cp "$src/$proof.lean" .
    lines=$(sed -nE "/^(private )?theorem $target /,/^$/=" "$proof.lean" | paste -sd '|' -)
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
    translate history
    translate sections
    translate calls
    translate operands
    translate buckets
    proofs HistoryBounds HistoryTail HistoryOrigins HistoryTemplate HistorySlices HistoryPreserve \
        HistorySections HistoryRetired HistoryData HistoryJump HistoryRoute \
        FieldArithmetic FieldWords FieldBytes FieldDecode FieldObserved FieldSpans \
        OverflowMode BucketBytes BucketRead BucketData BucketVisit BucketFinish BucketReach \
        BucketIterator BucketDimensions BucketOuter BucketSysv BucketAccess BucketProbes \
        BucketStep BucketWalk BucketStart BucketEnumerate BucketImage BucketSize BucketHeader
    for theorem in suffix admission checked provenance smallTail outside byteEq ranges preserved \
        gap seen first explained retiredOrigin inactive retainedAt Jump.target Jump.approved \
        Jump.route Jump.forwarding Field.pc32 Field.abs32 Field.full64 Field.pcPayload \
        Field.absPayload Field.fullPayload Field.afterCall Field.span Field.partition Field.twoFields \
        Bucket.splitCells Bucket.reach Bucket.singleBucket Bucket.sysvTable Bucket.bothProbes \
        Bucket.fullChain Bucket.visitAll Bucket.oneHead Bucket.nineWords Bucket.gnuTable; do
        grep -Fxq "'Evidence.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/ValidatorFaults.lean" .
    "$lean" -DwarningAsError=true -o ValidatorFaults.olean ValidatorFaults.lean
    cp "$src/ValidatorExamples.lean" Baseline.lean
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
