#!/usr/bin/env bash
# First run scripts/check-crates-aeneas.py --format elf --keep DIR FORK resolve-extract-types.
# Usage: verification/DriverEagerSelection.sh FORK DIR
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "$1" && pwd)
kept=$(cd "$2/elf" && pwd)
"$root/scripts/check-aeneas-build.sh" "$fork"
charon="$fork/charon/bin/charon"
aeneas="$fork/bin/aeneas"
cd "$fork/backends/lean"
unset LEAN_PATH
"$root/scripts/check-lean-version.sh" "$PWD/lean-toolchain"
libs=$(lake env printenv LEAN_PATH)
lean="$(lean --print-prefix)/bin/lean"
cd "$root"
source scripts/aeneas-control.sh
control_environment
for flag in true false; do
    mode=checked
    if [[ $flag == false ]]; then mode=unchecked; fi
    clean="$kept/$mode/resolve-extract-types/clean"
    test -f "$clean/ResolveExtractTypes.lean"
    out=$(mktemp -d "$kept/$mode/eager-control.XXXXXXXX")
    echo "Eager selection $mode in $out"
    export CARGO_TARGET_DIR="$root/target/controls-$flag"
    export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$flag CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$flag
    frontend --ullbc --dest "$out" -- --locked --no-default-features --lib \
        -p bald-resolve-extract -p bald-resolve-extract-expressions -p bald-resolve-extract-types
    (
        cd "$out"
        cat >selected.txt <<'MANIFEST'
resolve-extract +engine bald_resolve_extract::engine::select
resolve-extract +wrapper bald_resolve_extract::select_live_inputs
resolve-extract +loaded bald_resolve_extract::select_live_pipelined_globs
resolve-extract-expressions +prepare bald_resolve_extract_expressions::prepare
resolve-extract +predicate select::{impl * for *::{closure#3}<*>}::call_mut
MANIFEST
        control_program "$aeneas" selected.txt bald-resolve-extract
        control_program "$aeneas" selected.txt bald-resolve-extract-expressions
        cp "$root/verification/aeneas/control/ControlChunks.lean" .
        cp "$root/verification/aeneas/DriverEagerSelection"*.lean .
        cp "$clean/ResolveExtractTypes.lean" .
        export LEAN_PATH="$out:$kept/modules:$kept/reference:$libs"
        for m in ControlChunks Control_bald_resolve_extract Control_bald_resolve_extract_expressions \
            ResolveExtractTypes DriverEagerSelection DriverEagerSelectionCases \
            DriverEagerSelectionControl DriverEagerSelectionPath; do
            "$lean" -DwarningAsError=true -o "$m.olean" "$m.lean"
        done
    )
done
