#!/usr/bin/env bash
# Check WebAssembly element binding in both overflow modes.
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
project="$root/scripts/extract-aeneas-wasm-bind.py"
catalog="$root/scripts/wasm-bind-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    local module=element name=Element
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --dest-file "$PWD/$module.llbc" -- --crate-name "$module" --crate-type lib --edition 2024 \
        -C overflow-checks="$mode" -A dead_code "$module.rs"
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -all-computable -abort-on-error -no-progress-bar "$module.llbc"
    # Charon retains the MaybeUninit type for vec! in the function
    # case. No term may use it. Audit every proof dependency below.
    local external
    external=$(grep -E '^(axiom|opaque) ' "$name.lean" || :)
    if [[ $external != 'axiom core.mem.maybe_uninit.MaybeUninit (T : Type _) : Type' ||
          $(grep -c 'MaybeUninit' "$name.lean") != 4 ]] || grep -nE '\bsorry\b' "$name.lean"; then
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

check_fault() (
    local id=$1 clean=$2 wrong=$3 proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$out:$libs"
    python3 "$project" --case "$id"
    translate
    cp "$src/BindCases.lean" Counterexample.lean
    echo "open Wasm.BindCases" >> Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        BindCode|BindHeap) proof=BindPlan; target=operand ;;
        BindSkip|BindValue)
            proofs BindPlan BindBorrow
            proof=BindWrite; target=scatter ;;
        BindDirect|BindSingle)
            proofs BindPlan BindBorrow BindWrite BindSteps BindScan
            proof=BindPublic; target=direct ;;
        BindBound|BindBadType|BindRollback|BindLookup|BindMissing|BindKind|BindSaved|BindPublish)
            proofs BindPlan BindBorrow BindWrite
            proof=BindSteps
            case "$id" in
                BindBound|BindBadType|BindRollback) target=checkType ;;
                BindMissing) target=reject ;;
                BindPublish) target=publish ;;
                *) target=add ;;
            esac ;;
        *) echo "Unexpected element binding case $id" >&2; exit 1 ;;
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
    local id before after clean wrong
    while IFS=$'\t' read -r id before after clean wrong; do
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
    proofs BindPlan BindBorrow BindWrite BindSteps BindScan BindPublic BindOrder
    for theorem in operand good Writes.bound Writes.append ordered extend consume advance scatter writeback \
        checkType reject add publish accept stop more collect direct decoded atomic succeeds Writes.layout publication commonLimit
    do
        grep -hF "'Wasm.Bind.$theorem' " audit.log |
            grep -Eq '(does not depend on any axioms|depends on axioms: \[propext(, (Classical[.]choice, )?Quot[.]sound)?\])$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/BindCases.lean" Baseline.lean
    echo "open Wasm.BindCases" >> Baseline.lean
    awk -F '\t' 'NR > 1 { print "#guard " $1 " == " $4 }' "$catalog" >> Baseline.lean
    cat >> Baseline.lean <<'LEAN'
#guard test (.Function 2#u32) == some (1,[2],[(0,42)])
#guard pair .TypeIndex .SignedHeapType 0#u32 1#u32 == some (0,[0,1],[])
#guard pair .Global .Function 1#u32 1#u32 == some (0,[6,4],[(2,6),(0,4)])
#guard pair .Global .TypeIndex 2#u32 2#u32 == some (1,[2,2],[(0,42)])
#guard pair .TypeIndex .Global 2#u32 2#u32 == some (2,[2,2],[(0,42)])
LEAN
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
