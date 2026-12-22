#!/usr/bin/env bash
# Check WebAssembly wrap resolution in both overflow modes.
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
project="$root/scripts/extract-aeneas-wasm-wrap.py"
catalog="$root/scripts/wasm-wrap-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    local module=wrap name=Wrap
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --dest-file "$PWD/$module.llbc" -- --crate-name "$module" --crate-type lib --edition 2024 \
        -C overflow-checks="$mode" -A dead_code "$module.rs"
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -all-computable -abort-on-error -no-progress-bar "$module.llbc"
    if grep -nE '^(axiom|opaque)([[:space:]]|$)|\bsorry\b' "$name.lean"; then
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

# Only the mathematics and library lemmas are shared between runs.
proofs WasmText WrapPolicy

check_fault() (
    local id=$1 clean=$2 wrong=$3 proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$out:$libs"
    python3 "$project" --case "$id"
    translate
    cp "$src/WrapCases.lean" Counterexample.lean
    echo "open Wasm.WrapCases" >> Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        WrapReal|WrapAlias|WrapUnder) proof=WrapTarget; target=lookup ;;
        WrapMatch) proofs WrapTarget; proof=WrapSearch; target=compare ;;
        WrapPresent|WrapQuery|WrapEither|WrapAppend|WrapPast|WrapStep|WrapFinish)
            proofs WrapTarget WrapSearch
            proof=WrapRequest; target=query
            if [[ $id == WrapPast ]]; then target=stop; fi
            if [[ $id == WrapFinish ]]; then target=observe; fi ;;
        *) echo "Unexpected wrap resolution case $id" >&2; exit 1 ;;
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
    proofs WrapTarget WrapSearch WrapRequest WrapHistory
    for theorem in complete support aliasBytes lookup result compare member prior observe stop move query answer replay history
    do
        grep -hF "'Wasm.Wrap.$theorem' " "$out/audit.log" audit.log |
            grep -Eq '(does not depend on any axioms|depends on axioms: \[propext(, (Classical[.]choice, )?Quot[.]sound)?\])$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/WrapCases.lean" Baseline.lean
    echo "open Wasm.WrapCases" >> Baseline.lean
    awk -F '\t' 'NR > 1 { print "#guard " $1 " == " $4 }' "$catalog" >> Baseline.lean
    cat >> Baseline.lean <<'LEAN'
#guard exercise ["__real_"] [""] == some (true,["","__real_"])
#guard exercise ["__real___wrap_x"] ["x"] == some (true,["x"])
#guard exercise ["__wrap_λ"] ["λ"] == some (true,["λ","__wrap_λ"])
#guard exercise ["__reaL_x"] ["x"] == some (true,["x"])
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
