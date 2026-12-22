#!/usr/bin/env bash
# Recheck WebAssembly archive member selection with production arithmetic in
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
project="$root/scripts/extract-aeneas-wasm-width.py"
catalog="$root/scripts/wasm-width-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --start-from crate::width \
        --dest-file "$PWD/width.llbc" -- --crate-name width --crate-type lib \
        --edition 2024 -C overflow-checks="$mode" -A dead_code width.rs
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -abort-on-error -no-progress-bar width.llbc
    if grep -nE '^(axiom|opaque) ' Width.lean; then
        echo "Unexpected external declaration in Width" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o Width.olean Width.lean
}

proofs() {
    local mod
    for mod in "$@"; do cp "$src/$mod.lean" .; done
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --log audit.log \
        --flag=-DwarningAsError=true "$@"
}

common=(OverflowMode WasmIndex WidthRead WidthBlob WidthCompare)
features=("${common[@]}" WidthFeatures)
dispatch=("${features[@]}" WidthImports WidthClang WidthDispatch)
sections=("${dispatch[@]}" WidthMemory WidthCustom)

# A type or extraction failure alone is never evidence against the edit.
# Execute the changed code and require the catalogued wrong answer first.
check_fault() (
    local id=$1 clean=$2 wrong=$3 proof target lines
    mkdir "$id"
    cd "$id"
    export LEAN_PATH="$PWD:$libs"
    python3 "$project" --case "$id"
    translate
    cp "$src/WidthCases.lean" Counterexample.lean
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        X120) proofs "${features[@]}"; proof=WidthCustom; target=matching ;;
        X120.defined) proofs "${sections[@]}"; proof=WidthSections; target=fromDefinition ;;
        X120.imports) proofs "${features[@]}"; proof=WidthImports; target=fallback ;;
        X120.clang) proofs "${dispatch[@]}"; proof=WidthMemory; target=imported ;;
        X120.feature) proofs "${common[@]}"; proof=WidthFeatures; target=process ;;
        X120.linking) proofs "${sections[@]}"; proof=WidthSections; target=zero ;;
        *) echo "Unexpected WebAssembly archive case $id" >&2; exit 1 ;;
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
    proofs "${sections[@]}" WidthSections WidthChoice WidthFixture
    for theorem in small chunk byte blob contains compareArray process scan \
        ignored custom matching test32 names fallback aligned shortcut first afterCount dispatch \
        imported noTarget zero fromImports fromDefinition observed selected fixtureInput fixtureChoice
    do
        grep -F "'Wasm.Width.$theorem' depends on axioms: " audit.log |
            grep -Eq 'depends on axioms: \[propext, (Classical[.]choice, )?Quot[.]sound\]$' || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    for theorem in nextIndex endIndex; do
        grep -F "'Wasm.$theorem' depends on axioms: " audit.log |
            grep -Eq 'depends on axioms: \[propext, (Classical[.]choice, )?Quot[.]sound\]$'
    done
    cp "$src/WidthCases.lean" .
    "$lean" -DwarningAsError=true -o WidthCases.olean WidthCases.lean
    cp "$src/WidthExamples.lean" Baseline.lean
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
