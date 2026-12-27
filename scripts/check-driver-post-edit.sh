#!/usr/bin/env bash
# Check the value projections and the production caller in both Cargo modes.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
fork=$(realpath "${1:-$HOME/aeneas}")
aeneas="$fork/bin/aeneas"
charon="$fork/charon/bin/charon"
src="$root/verification/aeneas"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
scripts/check-lean-version.sh "$fork/backends/lean/lean-toolchain"
scripts/check-aeneas-build.sh "$fork"
python3 scripts/check-crates-aeneas.py --format elf --keep "$out/inputs" "$fork" args-types
libs=$(cd "$fork/backends/lean" && lake env printenv LEAN_PATH)
source scripts/aeneas-control.sh
cache=${CARGO_TARGET_DIR:-$out/inputs}
control_environment
for flag in true false; do
    mode=checked
    if [[ $flag == false ]]; then mode=unchecked; fi
    dir="$out/$mode"
    mkdir "$dir"
    cd "$dir"
    export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$flag CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$flag
    export CARGO_TARGET_DIR="$cache/cargo-$flag"
    frontend --ullbc --dest-file "$dir/bald_elf_finish.ullbc" -- --locked --no-default-features --lib -p bald-elf-finish
    control_program "$aeneas" "$src/control/driver-post-edit.manifest" bald-elf-finish
    inputs="$out/inputs/elf"
    export LEAN_PATH="$dir:$inputs/$mode/args-types/clean:$inputs/$mode/resolve-shard-state/clean:$inputs/modules:$libs"
    cp "$src"/DriverPostEdit{Guards,Frame,Trace,Carry,Entry,,Controls}.lean .
    for module in Control_bald_elf_finish DriverPostEdit{Guards,Frame,Trace,Carry,Entry,,Controls}; do
        lean -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.log"
    done
    printf 'import DriverPostEditGuards\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\nexample : DriverPostEdit.checked = %s := rfl\n' "$flag" > Mode.lean
    lean -DwarningAsError=true Mode.lean
    grep -E 'depends on axioms:|does not depend on any axioms' DriverPostEdit.log
    if grep 'depends on axioms:' DriverPostEdit*.log |
        grep -vE 'depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]$'; then
        exit 1
    fi
done
