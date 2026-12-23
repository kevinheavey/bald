#!/usr/bin/env bash
# Check WebAssembly runtime symbols, GC, section and export policy.
# Each overflow mode and every fault has an isolated extraction.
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
project="$root/scripts/extract-aeneas-wasm-runtime.py"
catalog="$root/scripts/wasm-runtime-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    local item
    local roots=()
    # Use the same policy module so the existing proofs apply directly.
    for item in init event output details setup validate policy connection offer imported own after \
        prepare debug policy_flags defaults memory_init runtime_{initial,link,install,abi,start,cmd,custom,metadata,gc}
    do
        roots+=(--start-from "crate::$item")
    done
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --no-code-duplication "${roots[@]}" --dest-file "$PWD/kind.llbc" -- \
        --crate-name kind --crate-type lib --edition 2024 -C overflow-checks="$mode" -A dead_code kind.rs
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -all-computable -abort-on-error -no-progress-bar kind.llbc
    if grep -nE '^(axiom|opaque)([[:space:]]|$)' Kind.lean; then
        echo "Unexpected external declaration in Kind" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o Kind.olean Kind.lean
}

proofs() {
    local mod
    for mod in "$@"; do cp "$src/$mod.lean" .; done
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --log audit.log \
        --flag=-DwarningAsError=true "$@"
}

policy=(CliText KindFlags KindPolicy KindNames KindConnection KindSections KindEntry KindReasons KindValidate RuntimeGate)
baseline=("${policy[@]}" RuntimeDefaults RuntimeWiring RuntimeAccess RuntimeBits RuntimeAbi RuntimeStart
    RuntimeCustom RuntimeMetadata RuntimeExports RuntimeCommand RuntimeFinish RuntimeHistory)

# Check the changed output, and require failure inside the advertised
# proof after all of its dependencies have been rebuilt successfully.
check_fault() (
    local id=$1 clean=$2 wrong=$3 proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$libs"
    python3 "$project" --case "$id"
    translate
    cp "$src/RuntimeCases.lean" Counterexample.lean
    echo "open Wasm.RuntimeCases" >> Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        RtShared) proofs "${policy[@]}"; proof=RuntimeWiring; target=configure ;;
        RtGc|RtMerge|RtDynamic|RtMode) proofs "${policy[@]}"; proof=RuntimeWiring; target=assign ;;
        RtReport) proofs "${policy[@]}"; proof=RuntimeWiring; target=collection ;;
        RtLlvm|RtDebug) proofs CliText KindFlags KindSections; proof=RuntimeCustom; target=custom ;;
        RtKeep) proofs CliText KindFlags KindSections; proof=RuntimeMetadata; target=metadata ;;
        RtEntry|RtOptional|RtUndefined|RtBulk)
            proofs CliText KindFlags KindEntry RuntimeAccess RuntimeExports; proof=RuntimeCommand; target=command ;;
        RtExplicit) proofs CliText KindFlags RuntimeAccess; proof=RuntimeExports; target=search ;;
        RtStartup) proofs KindFlags RuntimeAccess; proof=RuntimeStart; target=startup ;;
        RtGlobal) proofs KindFlags RuntimeAccess; proof=RuntimeStart; target=scan ;;
        RtIndex) proofs KindFlags RuntimeAccess; proof=RuntimeBits; target=readSlot ;;
        RtBit) proofs KindFlags RuntimeAccess; proof=RuntimeBits; target=bitValue ;;
        RtName|RtPic) proofs KindFlags RuntimeAccess RuntimeBits; proof=RuntimeAbi; target=fields ;;
        RtThreads) proofs KindFlags; proof=RuntimeAccess; target=threading ;;
        *) echo "Unexpected runtime case $id" >&2; exit 1 ;;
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
    for theorem in checks enabled gate connected defaultCheck collectionErrors stripErrors initial configure assign \
        collection access threading discriminant bitValue readSlot noSlot fields abi scan startup \
        mutableBase strips custom borrow lookup metadata explicitList search chosen different command \
        progress recovered allowed defaultCommand consumers
    do
        grep -F "'Wasm.Runtime.$theorem' depends on axioms: " audit.log |
            grep -Eq 'depends on axioms: \[propext(, (Classical[.]choice, )?Quot[.]sound)?\]$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/RuntimeCases.lean" .
    "$lean" -DwarningAsError=true -o RuntimeCases.olean RuntimeCases.lean
    cp "$src/RuntimeExamples.lean" Baseline.lean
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
