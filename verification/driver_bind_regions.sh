#!/usr/bin/env bash
# Usage: verification/driver_bind_regions.sh PATH_TO_BUILT_AENEAS NEW_OUTPUT_DIRECTORY
# Run standalone so the MIR and the three Aeneas roots come from this checkout.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "$1" && pwd)
base=$(realpath -m "$2")
[[ $base != "$root" && $base != "$root/"* ]]
mkdir "$base"
src="$root/verification/aeneas"
verifier="$root/verification/driver_bind_regions.py"
"$root/scripts/check-aeneas-build.sh" "$fork"
cd "$fork/backends/lean"
unset LEAN_PATH
"$root/scripts/check-lean-version.sh" "$PWD/lean-toolchain"
libs=$(lake env printenv LEAN_PATH)
lean="$(lean --print-prefix)/bin/lean"
aeneas="$fork/bin/aeneas"
charon="$fork/charon/bin/charon"
source "$root/scripts/aeneas-control.sh"
# Use the pinned extraction flags and roots directly.
source <(sed -n '/^extract() {/,/^}/p; /^key_numbers() {/,/^}/p' "$root/scripts/check-aeneas.sh")
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 PYTHONDONTWRITEBYTECODE=1
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$base/cargo}"
for mode in true false; do
    echo "dev overflow-checks=$mode debug-assertions=$mode"
    export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$mode CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$mode
    out="$base/$mode"
    mkdir "$out"
    cd "$out"
    export LEAN_PATH="$out:$libs"
    python3 "$verifier" project
    (
        control_environment
        rustc -vV
        export CARGO_TARGET_DIR="${AENEAS_CARGO_TARGET_DIR:-$base/charon}"
        key_numbers
    )
    for f in key_{numbers,prefix,bitmap}.llbc; do
        grep -q "\"overflow_checks\":$mode" "$f"
    done
    modules=(KeyPrefix KeyNumbers)
    if [[ $mode == true ]]; then
        deps=(MarkHot MarkMask LinkKeyRank LinkKeyByte LinkKeyWord LinkKeyCount LinkKeyLookup
              LinkKeyRebase LinkSlotWrites LinkKeyNumbering LinkKeyPrefix LinkKeyBases)
        for name in "${deps[@]}"; do cp "$src/$name.lean" .; done
        modules+=(KeyBitmap "${deps[@]}")
    else
        modules+=(DriverBindRegionsScalar LinkKeyPrefix LinkKeyBases)
    fi
    cp "$src"/DriverBindRegions*.lean .
    modules+=(DriverBindRegionsMir DriverBindRegionsSplit DriverBindRegions DriverBindRegionsCalls DriverBindRegionsControls)
    sha256sum shards.mir *.llbc *.lean >SHA256SUMS
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs 2 --flag=-DwarningAsError=true \
        "${modules[@]}" 2>&1 | tee proof.log
    python3 "$verifier" audit
    (
        cd mutation
        export LEAN_PATH="$PWD:$LEAN_PATH"
        cp ../DriverBindRegions{Split,}.lean .
        for mod in DriverBindRegionsMir DriverBindRegionsSplit; do
            "$lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
        done
        if "$lean" -DwarningAsError=true DriverBindRegions.lean >negative.log 2>&1; then
            echo "accepted nonzero initial sections" >&2
            exit 1
        fi
        grep -q 'unsolved goals' negative.log
        grep -q '1#u32' negative.log
    )
    echo "BindRegions $mode passed including nonzero initializer rejection"
done
