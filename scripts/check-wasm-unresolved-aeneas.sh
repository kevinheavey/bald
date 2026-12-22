#!/usr/bin/env bash
# Check switch histories, unresolved-symbol policy and the missing-export
# budget. Each overflow mode and every fault has an isolated extraction.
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
project="$root/scripts/extract-aeneas-wasm-unresolved.py"
catalog="$root/scripts/wasm-unresolved-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --start-from crate::fresh --start-from crate::event --start-from crate::query \
        --start-from crate::flags --start-from crate::route \
        --dest-file "$PWD/unresolved.llbc" -- --crate-name unresolved --crate-type lib \
        --edition 2024 -C overflow-checks="$mode" -A dead_code unresolved.rs
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -all-computable -abort-on-error -no-progress-bar unresolved.llbc
    if grep -nE '^(axiom|opaque)([[:space:]]|$)' Unresolved.lean; then
        echo "Unexpected external declaration in Unresolved" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o Unresolved.olean Unresolved.lean
}

proofs() {
    local mod
    for mod in "$@"; do cp "$src/$mod.lean" .; done
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --log audit.log \
        --flag=-DwarningAsError=true "$@"
}

baseline=(CliText UnresolvedFlags UnresolvedResolve UnresolvedHistory UnresolvedActions
    UnresolvedBudget UnresolvedSeries UnresolvedExports)

# Check the changed output, and require failure inside the advertised
# proof after all of its dependencies have been rebuilt successfully.
check_fault() (
    local id=$1 clean=$2 wrong=$3 proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$libs"
    python3 "$project" --case "$id"
    translate
    cp "$src/UnresolvedCases.lean" Counterexample.lean
    echo "open Wasm.UndefinedCases" >> Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        FlagReplace|FlagWarn|FlagHidden) proof=UnresolvedFlags; target=event_eq ;;
        FlagAllow|FlagImport|FlagBad|FlagDynamic)
            proofs CliText UnresolvedFlags; proof=UnresolvedResolve; target=resolve ;;
        ExportReport|ExportHard) proof=UnresolvedActions; target=access ;;
        ExportCap|ExportZero|ExportQuiet|ExportFatal|ExportSink)
            proof=UnresolvedActions; target=promote ;;
        *) echo "Unexpected unresolved-symbol case $id" >&2; exit 1 ;;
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
    export LEAN_PATH="$PWD:$libs"
    python3 "$project"
    translate
    proofs "${baseline[@]}"
    for theorem in start event_eq history allowed resolve bad good evaluate_eq invalid accumulated \
        everyPrefix recover access promote budget distinct delivery next series rejected exports
    do
        grep -F "'Wasm.Undefined.$theorem' depends on axioms: " audit.log |
            grep -Eq 'depends on axioms: \[propext(, (Classical[.]choice, )?Quot[.]sound)?\]$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/UnresolvedCases.lean" .
    "$lean" -DwarningAsError=true -o UnresolvedCases.olean UnresolvedCases.lean
    cp "$src/UnresolvedExamples.lean" Baseline.lean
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
