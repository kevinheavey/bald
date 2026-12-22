#!/usr/bin/env bash
# Check the allocator directly from its crate root and real arithmetic
# dependency. Recompile the crate and the affected proofs after every edit.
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
project="$root/scripts/extract-aeneas-spans.py"
catalog="$root/scripts/spans-aeneas-mutations.tsv"

compile() {
    local mod
    for mod in "$@"; do
        if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "$mod.lean"; then
            echo "Unexpected declaration in $mod" >&2
            exit 1
        fi
        "$lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
    done
}

python3 "$project" --check
cp "$root/verification"/LinkAllocation{Mir,}.lean "$src/OverflowMode.lean" "$src/SpanShape.lean" .
compile LinkAllocationMir LinkAllocation OverflowMode SpanShape

translate() {
    python3 "$project" "$@"
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --start-from crate::Room::place --start-from crate::Room::new \
        --start-from crate::cursor::Cursor::take --start-from crate::cursor::Cursor::new \
        --start-from crate::cursor::Cursor::next --start-from crate::cursor::Cursor::take_tail \
        --start-from crate::cursor::Cursor::reserve_template --include bald_arithmetic \
        --dest-file "$PWD/elf_replace_spans.llbc" -- --crate-name bald_elf_replace_spans \
        --crate-type lib --edition 2024 -C overflow-checks="$mode" \
        --extern bald_arithmetic="$out/$mode/libbald_arithmetic.rmeta" lib.rs
    "$fork/bin/aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins -dest . elf_replace_spans.llbc
    # Only the diagnostic renderer is outside the proof. The subtraction
    # of the used prefix, the Err return and the two borrows are retained.
    grep -Fxq 'axiom alloc.fmt.format : core.fmt.Arguments → Result String' ElfReplaceSpans.lean
    sed -i 's/^axiom alloc.fmt.format : core.fmt.Arguments → Result String$/def alloc.fmt.format (_ : core.fmt.Arguments) : Result String := ok ""/' ElfReplaceSpans.lean
    cp "$src"/{LinkAllocationRefines,SpanFront,SpanRooms,SpanSuffix,SpanRoute,SpanTemplate,SpanFaults}.lean .
    compile ElfReplaceSpans
}

# Do not put any baseline translation or proof about it on the mutant
# search path. Require the exact changed answer before testing rejection.
check_fault() (
    local id=$1 clean=$2 wrong=$3 proof=$4 target=$5 lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$out:$libs"
    translate --case "$id"
    cp SpanFaults.lean Witness.lean
    echo "open AllocationExamples" >> Witness.lean
    echo "#guard $id == $wrong && $id != $clean" >> Witness.lean
    "$lean" -DwarningAsError=true Witness.lean
    case "$proof" in
        LinkAllocationRefines) ;;
        SpanFront|SpanSuffix) compile LinkAllocationRefines ;;
        SpanRoute) compile LinkAllocationRefines SpanSuffix ;;
        *) echo "Unknown allocation proof $proof" >&2; exit 1 ;;
    esac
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
    local id file before after clean wrong proof target
    while IFS=$'\t' read -r id file before after clean wrong proof target; do
        check_fault "$id" "$clean" "$wrong" "$proof" "$target"
    done < <(lane_rows "$catalog" "$1")
)

check_mode() (
    local mode=$1 thm
    mkdir "$mode"
    cd "$mode"
    export LEAN_PATH="$PWD:$out:$libs"
    rustc --crate-name bald_arithmetic --crate-type lib --edition 2024 -C overflow-checks="$mode" \
        -Zalways-encode-mir --emit=metadata=libbald_arithmetic.rmeta "$root/crates/bald-arithmetic/src/lib.rs"
    translate
    compile LinkAllocationRefines SpanFront SpanRooms SpanSuffix SpanRoute SpanTemplate | tee audit.log
    for thm in create place append openSegment appendExact roomPlacement splitAt successive \
        paddingRemainder alignedOther advance tail route templateThenAppend; do
        grep -Fxq "'LinkAllocation.Extracted.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log || {
            echo "Unexpected or missing axiom report for $thm ($mode)" >&2
            exit 1
        }
    done
    compile SpanFaults
    cp "$src/SpanExamples.lean" .
    awk -F '\t' 'NR > 1 {print "#guard " $1 " == " $5}' "$catalog" >> SpanExamples.lean
    compile SpanExamples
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
