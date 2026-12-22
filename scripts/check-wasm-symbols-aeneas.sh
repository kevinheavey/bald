#!/usr/bin/env bash
# Recheck WebAssembly symbol selection with production arithmetic in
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
project="$root/scripts/extract-aeneas-wasm-symbols.py"
catalog="$root/scripts/wasm-symbols-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --start-from crate::new --start-from crate::submit --start-from crate::demand \
        --dest-file "$PWD/variants.llbc" -- --crate-name variants --crate-type lib \
        --edition 2024 -C overflow-checks="$mode" -A dead_code variants.rs
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -abort-on-error -no-progress-bar variants.llbc
    if grep -nE '^(axiom|opaque) ' Variants.lean; then
        echo "Unexpected external declaration in Variants" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o Variants.olean Variants.lean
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
    local id=$1 clean=$2 wrong=$3 proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$libs"
    python3 "$project" --case "$id"
    translate
    cp "$src/VariantCases.lean" Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        X62) proof=VariantPolicy; target=definition ;;
        X62.merge) proof=VariantPolicy; target=reference ;;
        X62.search) proofs VariantPolicy; proof=VariantLookup; target=locate ;;
        X62.query)
            proofs VariantPolicy VariantLookup VariantSafety VariantRows
            proof=VariantWrite; target=observe ;;
        X62.rewrite)
            proofs VariantPolicy VariantLookup VariantSafety VariantOffer VariantRequest \
                VariantDemand VariantRows VariantWrite VariantInvariant VariantExact
            proof=VariantStep; target=decision ;;
        *) echo "Unexpected WebAssembly signature case $id" >&2; exit 1 ;;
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
    export LEAN_PATH="$PWD:$libs"
    python3 "$project"
    translate
    proofs VariantPolicy VariantLookup VariantSafety VariantOffer VariantRequest VariantDemand \
        VariantRows VariantWrite VariantInvariant VariantExact VariantStep VariantHistory
    for theorem in definition reference transition_eq locate demand_rule permitted writeback observe \
        Safe.valid Safe.exact decision step history initial fresh
    do
        grep -F "'Wasm.Signature.$theorem' depends on axioms: " audit.log |
            grep -Eq 'depends on axioms: \[propext, (Classical[.]choice, )?Quot[.]sound\]$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/VariantCases.lean" .
    "$lean" -DwarningAsError=true -o VariantCases.olean VariantCases.lean
    cp "$src/VariantExamples.lean" Baseline.lean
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
