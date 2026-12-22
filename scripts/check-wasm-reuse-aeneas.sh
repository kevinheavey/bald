#!/usr/bin/env bash
# Recheck WebAssembly reuse operations with production arithmetic in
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
project="$root/scripts/extract-aeneas-wasm-reuse.py"
catalog="$root/scripts/wasm-reuse-aeneas-mutations.tsv"

python3 "$project" --check

translate() {
    local crate=$1 module=${1^}
    local -a flags=()
    if [[ $crate == reframe ]]; then
        flags=(--start-from crate::offset --start-from crate::select --no-doc-comments)
    elif [[ $crate == patch ]]; then
        flags=(--consts values --start-from crate::encode --start-from crate::decode)
    fi
    "$fork/charon/bin/charon" rustc --preset=aeneas "${flags[@]}" --dest-file "$PWD/$crate.llbc" -- \
        --crate-name "$crate" --crate-type lib --edition 2024 -C overflow-checks="$mode" \
        -A dead_code "$crate.rs"
    "$fork/bin/aeneas" -backend lean -sequential -filter-trait-methods -checks \
        -abort-on-error -no-progress-bar "$crate.llbc"
    if grep -nE '^(axiom|opaque) ' "$module.lean"; then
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
    for module in OverflowMode FieldWords WasmMask WasmArithmetic Claims Patch; do
        if [[ $module != "${crate^}" ]]; then
            ln -s "$baseline/$module."{olean*,ir*} .
        fi
    done
    if [[ $crate == reframe ]]; then
        cp "$src/ReframeCases.lean" Counterexample.lean
    else
        cp "$src/ReuseFaults.lean" Counterexample.lean
    fi
    echo "#guard $id == $wrong && $id != $clean" >> Counterexample.lean
    "$lean" -DwarningAsError=true Counterexample.lean
    case "$id" in
        WAS1) proofs ReframeOrder ReframeCmp; proof=ReframeSearch; target=search ;;
        WAS1.field) proof=ReframeMaps; target=lookupField ;;
        WAS1.body) proof=ReframeMaps; target=lookupPrevious ;;
        WAS1.caller|WAS1.last|WAS1.payload)
            proofs ReframeOrder ReframeCmp ReframeSearch ReframeMaps ReframeArithmetic \
                ReframeField ReframeDelta ReframeDestination
            proof=ReframeRoute; target=resolve ;;
        WAS4) proofs ClaimOrder ClaimInsert; proof=ClaimCheck; target=decideEnd ;;
        WAS4.bound) proofs ClaimOrder ClaimInsert; proof=ClaimCheck; target=lookup ;;
        WAS4.insert) proofs ClaimOrder ClaimInsert ClaimCheck; proof=ClaimAccept; target=accept ;;
        WAS7)
            proofs PatchBytes PatchRow PatchEncode PatchColumns
            proof=PatchRead; target=step ;;
        WAS7.count|WAS7.tail)
            proofs PatchBytes PatchRow PatchEncode PatchColumns PatchRead PatchLoop PatchHeader
            proof=PatchFrame; target=separate ;;
        WAS7.width) proofs PatchBytes; proof=PatchRow; target=select ;;
        WAS7.index) proofs PatchBytes PatchRow; proof=PatchEncode; target=append ;;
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
    translate reframe
    translate claims
    translate patch
    proofs OverflowMode FieldWords ClaimOrder ClaimInsert ClaimCheck ClaimAccept ClaimHistory ClaimSingle \
        PatchBytes PatchRow PatchEncode PatchColumns PatchRead PatchLoop PatchHeader PatchFrame \
        PatchRecovery PatchPrefix WasmMask WasmArithmetic ReframeOrder ReframeCmp ReframeSearch \
        ReframeMaps ReframeArithmetic ReframeField ReframeDelta ReframeDestination ReframeRoute \
        ReframeCases ReframeFixture ReframeStride ReframeCutover
    for theorem in predecessor inserted lookup decideEnd accept history fresh exclusive \
        select written step loopRows records header short incomplete separate dimensions malformed \
        recover roundTrip onePrefix scan search lookupField lookupBody lookupPrevious move shift \
        fieldOffset_eq relocate viaPrevious translate_eq resolve ordinal cutover priority
    do
        grep -Eq "^'Wasm[.](Patch|Claim|Reframe|Cutover)[.]$theorem' depends on axioms: \[propext, (Classical[.]choice, )?Quot[.]sound\]$" audit.log || {
            echo "Missing or unexpected axiom report for $theorem ($mode)" >&2
            exit 1
        }
    done
    cp "$src/ReuseFaults.lean" .
    "$lean" -DwarningAsError=true -o ReuseFaults.olean ReuseFaults.lean
    cp "$src/ReuseExamples.lean" Baseline.lean
    cp "$src/ReframeExamples.lean" Offsets.lean
    awk -F '\t' '$2 == "reframe" { print "#guard " $1 " == " $5 }' "$catalog" >> Offsets.lean
    "$lean" -DwarningAsError=true Offsets.lean
    awk -F '\t' 'NR > 1 && $2 != "reframe" { print "#guard " $1 " == " $5 }' "$catalog" >> Baseline.lean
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
