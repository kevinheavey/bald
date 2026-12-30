#!/usr/bin/env bash
# Recheck WebAssembly memory arguments, limits and diagnostics with production arithmetic in
# both overflow modes. All writes, including mutations, stay in a temp dir.
set -euo pipefail
if (( $# != 1 )); then
    echo "usage: $0 PATH_TO_BUILT_AENEAS_FORK" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
source "$root/scripts/aeneas-fault-lanes.sh"
fork=$(cd "$1" && pwd)
"$root/scripts/check-aeneas-build.sh" "$fork"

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
project="$root/scripts/extract-aeneas-wasm-limits.py"
catalog="$root/scripts/wasm-limits-aeneas-mutations.tsv"

python3 "$project" --check

# What the claim about whole links asks of a memory.
mkdir reference
(cd "$root/verification" && PATH="$(dirname "$lean"):$PATH" LEAN_PATH="$out/reference" \
    python3 "$root/scripts/compile-lean.py" --deps WasmLinkLimited)

translate() {
    local roots=()
    if [[ ${1:-} != Arg* ]]; then
        roots+=(--start-from crate::evaluate --start-from crate::observe --start-from crate::sizes)
    fi
    if [[ ${1:-} != Limit* ]]; then
        roots+=(--start-from crate::fresh --start-from crate::event --start-from crate::query)
    fi
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --no-code-duplication "${roots[@]}" \
        --dest-file "$PWD/limits.llbc" -- --crate-name limits --crate-type lib \
        --edition 2024 -C overflow-checks="$mode" -A dead_code limits.rs
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -all-computable -abort-on-error -no-progress-bar limits.llbc
    if grep -nE '^(axiom|opaque)([[:space:]]|$)' Limits.lean; then
        echo "Unexpected external declaration in Limits" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o Limits.olean Limits.lean
}

# Compile only the descriptor writer. Both translations use the same
# production policy fields. The wrapper's allocation is unreachable here.
translate_writer() {
    python3 "$root/scripts/extract-aeneas-wasm.py"
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --start-from crate::memory_type --dest-file "$PWD/wire.llbc" -- \
        --crate-name wire --crate-type lib --edition 2024 -C overflow-checks="$mode" \
        -A dead_code -A unused_variables wire.rs
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -all-computable -abort-on-error -no-progress-bar wire.llbc
    if grep -nE '^(axiom|opaque)([[:space:]]|$)' Wire.lean; then
        echo "Unexpected external declaration in the descriptor writer" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o Wire.olean Wire.lean
}

proofs() {
    local mod
    for mod in "$@"; do cp "$src/$mod.lean" .; done
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --log audit.log \
        --flag=-DwarningAsError=true "$@"
}

sizes=(LimitReport OverflowMode LimitPages)
requests=("${sizes[@]}" LimitHeap LimitInitial)
fields=("${requests[@]}" LimitGrowth LimitFormat LimitPlan LimitFirst)
baseline=("${fields[@]}" LimitPublic LimitRules LimitEncoding LimitLayout LimitRound LimitValid LimitFits LimitAccess LimitBytes)
words=(OperandSlots CliText OperandDecimal)
numbers=("${words[@]}" OperandNumber OperandDecision)
messages=("${numbers[@]}" OperandResolve OperandMessages)
baseline+=("${messages[@]}" OperandHistory OperandChoice OperandReports OperandDelivery OperandLayout)

# Check the changed output, and require failure inside the advertised
# proof after all of its dependencies have been rebuilt successfully.
check_fault() (
    local id=$1 clean=$2 wrong=$3 proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$libs"
    python3 "$project" --case "$id"
    translate "$id"
    if [[ $id = Arg* ]]; then
        cp "$src/OperandCases.lean" Counterexample.lean
    else
        cp "$src/LimitCases.lean" Counterexample.lean
    fi
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        LimitCursor) proofs LimitReport; proof=LimitHeap; target=heap ;;
        LimitRequest|LimitCeiling) proofs "${sizes[@]}" LimitHeap; proof=LimitInitial; target=initial ;;
        LimitLower|LimitZero|LimitPic) proofs "${requests[@]}"; proof=LimitGrowth; target=growthCheck ;;
        LimitPages) proofs LimitReport OverflowMode; proof=LimitPages; target=new ;;
        LimitLast|LimitFormat) proofs "${sizes[@]}"; proof=LimitFormat; target=formatCheck ;;
        LimitBytes) proof=LimitBytes; target=sizes_ok ;;
        LimitList) proofs "${fields[@]}"; proof=LimitPublic; target=diagnostics ;;
        ArgSet) proof=OperandSlots; target=set ;;
        ArgFixed) proof=OperandSlots; target=lock ;;
        ArgPlus|ArgSigned|ArgBad) proofs "${words[@]}"; proof=OperandNumber; target=number ;;
        ArgPage|ArgZero|ArgConflict) proofs "${numbers[@]}"; proof=OperandResolve; target=resolve ;;
        ArgOrder|ArgSecondary) proofs "${messages[@]}"; proof=OperandReports; target=slots_eq ;;
        ArgEcho) proofs "${messages[@]}"; proof=OperandReports; target=emit ;;
        *) echo "Unexpected WebAssembly limit case $id" >&2; exit 1 ;;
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
    local mode=$1 theorem group
    mkdir "$mode"
    cd "$mode"
    export LEAN_PATH="$PWD:$libs"
    python3 "$project"
    translate
    translate_writer
    proofs "${baseline[@]}" WireDigits WireBits WireWrite WireEnd WireFlags WireMemory \
        LimitWire LimitBoundary
    LEAN_PATH="$PWD:$out/reference:$libs" proofs LimitClaim
    for theorem in push collect new round divide heapCount heap initialCount initial maximumCount \
        growthCheck formatCheck count all fast limits_eq length recorded diagnostics evaluate_eq \
        checkHeap clean format_ok silent accepts rejects scale growthCap pageCap byteCap cursor \
        initial_exact covers maximum_exact grows_iff valid heap_valid initial_valid explicit_bounds \
        enough accepts_iff layout access publicLayout sameFields encodedLayout longest limits_sized limits_valid sizes_ok sizes_named
    do
        grep -F "'Wasm.Limits.$theorem' depends on axioms: " audit.log |
            grep -Eq 'depends on axioms: \[propext, (Classical[.]choice, )?Quot[.]sound\]$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    for theorem in choose inputs plus grammar exactSigned byteCount nonzero \
        marked pages deliver fromEdits fresh_eq history layoutAfterEdits \
        numericError conflict atMostFive clean number untouched record \
        emit slots_eq maximum_eq resolve Fields.shape Fields.index_val Fields.get \
        Fields.update stored set lock
    do
        grep -F "'Wasm.Operands.$theorem' depends on axioms: " audit.log |
            grep -Eq 'depends on axioms: \[propext(, (Classical[.]choice, )?Quot[.]sound)?\]$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    for group in Limit Operand; do
        cp "$src/${group}Cases.lean" .
        "$lean" -DwarningAsError=true -o "${group}Cases.olean" "${group}Cases.lean"
        # LimitExamples and OperandExamples.
        cp "$src/${group}Examples.lean" Baseline.lean
        awk -F '\t' -v group="$group" '
            ($1 ~ /^Arg/) == (group == "Operand") && NR > 1 { print "#guard " $1 " == " $5 }
        ' "$catalog" >> Baseline.lean
        "$lean" -DwarningAsError=true Baseline.lean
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
