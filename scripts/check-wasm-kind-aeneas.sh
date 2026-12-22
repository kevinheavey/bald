#!/usr/bin/env bash
# Verify WebAssembly configuration and link diagnostics over production
# Rust. Each overflow mode and every fault has an isolated extraction.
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
project="$root/scripts/extract-aeneas-wasm-kind.py"
catalog="$root/scripts/wasm-kind-aeneas-mutations.tsv"

python3 "$project" --check

# Requesting Iterator::size_hint from the range producer also makes
# Charon extract unrelated overrides for every other iterator in the crate.
# Keep this probe separate so both translations remain free of externals.
translate() {
    local crate=$1 file=$2 name
    local args=()
    shift 2
    for name in "$@"; do args+=(--start-from "crate::$name"); done
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --no-code-duplication "${args[@]}" --dest-file "$PWD/$crate.llbc" -- \
        --crate-name "$crate" --crate-type lib --edition 2024 -C overflow-checks="$mode" -A dead_code kind.rs
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -all-computable -abort-on-error -no-progress-bar "$crate.llbc"
    if grep -nE '^(axiom|opaque)([[:space:]]|$)' "$file.lean"; then
        echo "Unexpected external declaration in $file" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o "$file.olean" "$file.lean"
}

translate_policy() {
    translate kind Kind init event output details extent address setup validate policy connection \
        offer limited explain own imported after prepare combine debug policy_flags defaults workers memory_init
}

proofs() {
    local mod
    for mod in "$@"; do cp "$src/$mod.lean" .; done
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --log audit.log \
        --flag=-DwarningAsError=true "$@"
}

baseline=(OverflowMode CliText KindFlags KindNames KindOwned KindMemory KindBounds KindAddress
    KindPolicy KindConnection KindMessages KindBudget KindPrefix KindLimit KindInterface
    KindProducer KindQuota KindPoll KindHint KindEntry KindSections KindReasons KindValidate
    KindRules KindJudgment KindChain KindWorkers KindEnd KindDefaults KindDiagnostic KindCompress)

# Check the changed output, and require failure inside the advertised
# proof after all of its dependencies have been rebuilt successfully.
check_fault() (
    local id=$1 clean=$2 wrong=$3 proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$libs"
    python3 "$project" --case "$id"
    translate_policy
    cp "$src/KindCases.lean" Counterexample.lean
    echo "open Wasm.OutCases" >> Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        OutPie) proof=KindFlags; target=stepFlag ;;
        OutBoth) proof=KindFlags; target=outputFlags ;;
        OutEntry) proof=KindFlags; target=properties ;;
        OutFull) proofs OverflowMode; proof=KindBounds; target=bounds ;;
        OutSlot) proofs OverflowMode KindBounds; proof=KindAddress; target=locations ;;
        OutTable) proofs KindFlags; proof=KindPolicy; target=configure ;;
        OutMaximum) proofs KindFlags; proof=KindPolicy; target=policyFields ;;
        OutMemory) proofs KindFlags; proof=KindNames; target=selection ;;
        OutComma) proofs CliText; proof=KindOwned; target=named ;;
        OutCopy) proofs CliText; proof=KindOwned; target=owned ;;
        OutThread) proofs KindFlags KindPolicy KindNames; proof=KindConnection; target=threading ;;
        OutOrder) proof=KindMessages; target=stream ;;
        OutLimit) proofs OverflowMode KindBounds; proof=KindBudget; target=beginAt ;;
        OutRead) proofs OverflowMode KindBounds; proof=KindBudget; target=beginAt ;;
        OutStop) proofs OverflowMode KindBounds; proof=KindBudget; target=line ;;
        OutStrip) proofs KindFlags; proof=KindSections; target=alsoDebug ;;
        OutGc) proofs KindFlags CliText; proof=KindEntry; target=collects ;;
        OutEmpty) proofs KindFlags KindSections CliText KindEntry KindReasons; proof=KindValidate; target=validate ;;
        OutDebug) proofs KindFlags KindSections CliText KindEntry KindReasons; proof=KindValidate; target=validate ;;
        OutRule) proofs KindFlags KindSections CliText KindEntry KindReasons KindValidate; proof=KindRules; target=rules ;;
        OutWorker) proofs KindFlags KindSections CliText KindEntry KindReasons KindValidate KindRules; proof=KindChain; target=build ;;
        *) echo "Unexpected output policy case $id" >&2; exit 1 ;;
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
    translate_policy
    translate probe Probe stream hint
    proofs "${baseline[@]}"
    for theorem in outputFlags properties history selection nameHistory memoryKind owned both named \
        initialNames memoryAfterEdits bounds locations tableSlots configure linkCheck policyFields \
        threading interfaces stream reportAll Budget.capacityVal Budget.beginAt Budget.stopped \
        Budget.exhausted Budget.line Budget.prefixLines Budget.print_eq Budget.limit Budget.collect \
        Budget.phases anyConflict forced sameReports silent checked Probe.start Probe.advance \
        Probe.done Probe.shut Probe.finish Probe.read Probe.report_eq Probe.last Probe.give \
        Probe.initial Probe.nextLine Probe.reach Probe.calls Probe.remaining Probe.first \
        Probe.observe Link.named Link.collects Link.defaultName Link.spelling Link.strip_eq \
        Link.alsoDebug Link.exposed Link.requested Link.ready Link.active Link.validate \
        Link.slotValue Link.rules Link.mask Link.judgment Link.divide Link.choose Link.selectRow \
        Link.build Link.workerLines Link.display_eq Link.fits Link.together Link.budget \
        Link.afterSwitches Link.link Link.settings Link.defaultReasons Link.withEntry \
        Link.workerInputs Link.order Link.diagnostics Link.compressionErrors
    do
        grep -F "'Wasm.Kind.$theorem' depends on axioms: " audit.log |
            grep -Eq 'depends on axioms: \[propext(, (Classical[.]choice, )?Quot[.]sound)?\]$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/KindCases.lean" .
    "$lean" -DwarningAsError=true -o KindCases.olean KindCases.lean
    cp "$src/KindExamples.lean" Baseline.lean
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
