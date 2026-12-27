#!/usr/bin/env bash
# Supply the --keep directories of the ELF catalog runs for undefined-diagnose
# (--clean-only suffices) and elf-lto-diagnostics (including QuietNames).
set -euo pipefail
if (( $# != 3 )); then
    echo "usage: $0 AENEAS_FORK DIAGNOSE_KEEP LTO_KEEP" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "$1" && pwd)
diag=$(cd "$2/elf" && pwd)
lto=$(cd "$3/elf" && pwd)
src=$root/verification/aeneas
"$root/scripts/check-aeneas-build.sh" "$fork"
cd "$fork/backends/lean"
unset LEAN_PATH
"$root/scripts/check-lean-version.sh" "$PWD/lean-toolchain"
libs=$(lake env printenv LEAN_PATH)
lean="$(lean --print-prefix)/bin/lean"
# shellcheck source=scripts/aeneas-control.sh
source "$root/scripts/aeneas-control.sh"
control_environment
charon=$fork/charon/bin/charon
aeneas=$fork/bin/aeneas
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cat "$src/control/"{quiet-lto,driver}.manifest >"$out/manifest"
crates=(elf-lto-diagnostics elf-prepare elf-provide-facts elf-archive-prepare elf-finish elf-driver
    elf-finish-resolution elf-driver-state performance-policy link-lto-plugin)
args=()
for crate in "${crates[@]}"; do args+=(-p "bald-$crate"); done
for mode in checked unchecked; do
    flag=true
    if [[ $mode == unchecked ]]; then flag=false; fi
    mkdir "$out/$mode"
    cd "$out/$mode"
    export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$flag CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$flag
    export CARGO_TARGET_DIR="${AENEAS_CARGO_TARGET_DIR:-$out}/$mode/target"
    frontend --ullbc --dest "$PWD" -- --locked --no-default-features --lib "${args[@]}"
    export LEAN_PATH="$PWD:$diag/$mode/undefined-diagnose/clean:$diag/modules:$lto/$mode/elf-lto-diagnostics/clean:$libs"
    modules=()
    for crate in "${crates[@]}"; do
        control_program "$aeneas" "$out/manifest" "bald-$crate"
        modules+=("Control_bald_${crate//-/_}")
    done
    cp "$src"/Driver{DiagnosticRoom*,PositiveDiag*,DiagLive*,ResolutionState*,QuietLto*}.lean .
    modules+=(DriverDiagnosticRoomTables DriverDiagnosticRoom DriverPositiveDiagCandidates DriverPositiveDiag
        DriverDiagLive DriverDiagLiveUse DriverDiagLiveControls DriverResolutionStateFields
        DriverResolutionStateControl DriverResolutionStateBinder DriverResolutionState DriverResolutionStateControls
        DriverQuietLtoCheck DriverQuietLtoCases DriverQuietLtoPrepare DriverQuietLtoCarry DriverQuietLtoFinish
        DriverQuietLto DriverQuietLtoControls)
    for module in "${modules[@]}"; do
        echo "$mode $module"
        "$lean" -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
    done
done
