#!/usr/bin/env bash
# Recheck WebAssembly framing, layout and encoders with production arithmetic in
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
project="$root/scripts/extract-aeneas-wasm.py"
catalog="$root/scripts/wasm-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    local crate=$1 module=${1^}
    local -a roots=() options=()
    if [[ $crate == wire ]]; then
        roots=(--start-from crate::wrapper_body --start-from crate::memory_type)
        options=(-all-computable)
    fi
    "$fork/charon/bin/charon" rustc --preset=aeneas "${roots[@]}" --dest-file "$PWD/$crate.llbc" -- \
        --crate-name "$crate" --crate-type lib --edition 2024 -C overflow-checks="$mode" \
        -A dead_code -A unused_variables "$crate.rs"
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -abort-on-error -no-progress-bar "${options[@]}" "$crate.llbc"
    # Charon reaches the type in Box allocation while expanding vec![0].
    # It occurs only in its own declaration. All operations must compute
    # and the dependencies of the proofs below must exclude this type.
    local external
    external=$(grep -E '^(axiom|opaque) ' "$module.lean" || :)
    if [[ $crate == wire && $external == 'axiom core.mem.maybe_uninit.MaybeUninit (T : Type _) : Type' ]]; then
        [[ $(grep -c 'MaybeUninit' "$module.lean") == 4 ]]
    elif [[ -n $external ]]; then
        echo "$external" >&2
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
    for module in OverflowMode Names Extent Memory; do
        if [[ $module != "${crate^}" ]]; then
            ln -s "$baseline/$module."{olean*,ir*} .
        fi
    done
    if [[ $crate == wire ]]; then
        cp "$src/WireCases.lean" Counterexample.lean
    else
        cp "$src/WasmFaults.lean" Counterexample.lean
    fi
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        X83)
            proofs WasmDigits
            proof=WasmCursor; target=overflow ;;
        X84)
            proofs WasmDigits WasmCursor WasmLength WasmNameRange
            proof=WasmCustom; target=isolated ;;
        X85) proofs WasmDigits; proof=WasmNameRange; target=exactName ;;
        PaddedCode|PaddedData)
            proofs WasmDigits WasmCursor WasmLength WasmNameRange WasmFive
            proof=WasmFrames; target=${id,} ;;
        RoomStep)
            proofs WasmMask WasmArithmetic WasmStep
            proof=WasmCandidates; target=findStep ;;
        X95)
            proofs WasmMask WasmArithmetic
            proof=WasmPlace; target=stack ;;
        X96)
            proofs WasmMask WasmArithmetic WasmPlace
            proof=WasmHeap; target=heap ;;
        X145)
            proofs WasmMask WasmArithmetic WasmReserve
            proof=WasmPublish; target=publication ;;
        WAS6)
            proofs WasmMask WasmArithmetic WasmPlace WasmHeap WasmCommon
            proof=WasmCell; target=cell ;;
        ExactFit)
            proofs WasmMask WasmArithmetic
            proof=WasmReserve; target=reserve ;;
        UlebPair)
            proofs WireDigits WireBits
            proof=WireWrite; target=pending ;;
        UlebFinal)
            proofs WireDigits WireBits WireWrite
            proof=WireEnd; target=write ;;
        CommandLocal)
            proofs WasmIndex WireDigits WireBits WireWrite WireEnd
            proof=WireLocals; target=forward ;;
        CommandTarget|CommandDispatch)
            proofs WasmIndex WireDigits WireBits WireWrite WireEnd WireLocals
            proof=WireWrapper; target=shape ;;
        MemoryFlags|MemoryMaximum|MemoryExponent)
            proofs WireDigits WireBits WireWrite WireEnd
            proof=WireFlags; target=order ;;
        *) echo "Unexpected WebAssembly case $id" >&2; exit 1 ;;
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
    translate names
    translate extent
    translate memory
    translate wire
    proofs OverflowMode WasmDigits WasmCursor WasmLength WasmNameRange WasmCustom WasmFive WasmFrames WasmShort \
        WasmMask WasmArithmetic WasmPlace WasmHeap WasmReserve WasmPublish WasmStep WasmCandidates \
        WasmSearch WasmScale WasmSpan WasmFraming WasmRoom \
        WasmCommon WasmCell WasmWriteback WasmSequence WasmLayout WasmWide \
        WasmIndex WireDigits WireBits WireWrite WireEnd WireRound WireLocals WireWrapper WireFlags WireMemory
    for theorem in width length_eq position marked bare pair pending write index decodeDigits consume \
        roundTrip instruction extent forward bracket shape wrapper order single maximum exponent memoryType memoryBound
    do
        grep -F "'Wasm.Wire.$theorem' depends on axioms: " audit.log |
            grep -Eq 'depends on axioms: \[propext, (Classical[.]choice, )?Quot[.]sound\]$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    for theorem in lengthField exactName sizeAndPosition isolated nameBytes encoded paddedDigits paddedCode \
        paddedData shortData masked shifted alignment alignedAt stack heap placedHeap reserve initial \
        publication eitherStep plateau nextValue findStep pick allowance nextPower host checked framing \
        codeSpan room roomGrowth includeMaxima alignPower cell allSlots ranges minimal wide
    do
        grep -Eq "^'Wasm[.]Room[.]$theorem' depends on axioms: \[propext, (Classical[.]choice, )?Quot[.]sound\]$" audit.log || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/WasmFaults.lean" .
    "$lean" -DwarningAsError=true -o WasmFaults.olean WasmFaults.lean
    cp "$src/WireCases.lean" .
    "$lean" -DwarningAsError=true -o WireCases.olean WireCases.lean
    cp "$src/WireExamples.lean" .
    "$lean" -DwarningAsError=true WireExamples.lean
    { echo 'import WireCases'; cat "$src/WasmExamples.lean"; } > Baseline.lean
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
