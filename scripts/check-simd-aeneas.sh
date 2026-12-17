#!/usr/bin/env bash
# Re-extract Bald's SIMD code with the pinned Aeneas fork and check the Lean proofs.
set -euo pipefail
if [[ -n ${FEARLESS_SIMD_ARCHIVE:-} ]]; then
    FEARLESS_SIMD_ARCHIVE=$(realpath -e "$FEARLESS_SIMD_ARCHIVE")
fi
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "${1:?usage: check-simd-aeneas.sh PATH_TO_BUILT_AENEAS_FORK}" && pwd)
pin=6f2bb48363671f22e819fa395bd44295ae571cf2
if [[ $(git -C "$fork" rev-parse HEAD) != "$pin" ||
      $(git -C "$fork/charon" rev-parse HEAD) != "$(tail -1 "$fork/charon-pin")" ]]; then
    echo "Expected kevinheavey/aeneas at $pin and its pinned Charon" >&2
    exit 1
fi
cd "$fork/backends/lean"
unset LEAN_PATH
libs=$(lake env printenv LEAN_PATH)
lean="$(lean --print-prefix)/bin/lean"
"$lean" --version | grep -F 'version 4.36.0,'
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
rustc -vV | grep -Fx 'host: x86_64-unknown-linux-gnu'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
export LEAN_PATH="$out:$libs"
crate=fearless_simd-1.3.0
archive=${FEARLESS_SIMD_ARCHIVE:-$out/$crate.crate}
if [[ ! -f "$archive" ]]; then
    curl -fsSL --retry 3 "https://static.crates.io/crates/fearless_simd/$crate.crate" -o "$archive"
fi
sha=6a7107516a8be9a4ffe92495f3dbfe04348be0ad18f17c67a1d846511f99e599
echo "$sha  $archive" | sha256sum -c -
python3 - "$root/Cargo.lock" "$sha" <<'PY'
import sys
import tomllib
with open(sys.argv[1], "rb") as src:
    locks = [p["checksum"] for p in tomllib.load(src)["package"] if p["name"] == "fearless_simd"]
if locks != [sys.argv[2]]:
    raise SystemExit("Review the SIMD models for the new fearless_simd version")
PY
tar xzf "$archive"
rustc --crate-type rlib --crate-name fearless_simd --edition 2024 --cfg 'feature="std"' \
    "$crate/src/lib.rs" -o libfearless_simd.rlib
python3 "$root/scripts/extract-simd-aeneas.py" "$root"
for name in kernels hash masks callers; do
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot "$(rustc --print sysroot)" --dest-file "$name.llbc" -- \
        --crate-name "$name" --crate-type lib --edition 2024 --cfg 'feature="simd"' -A dead_code \
        --extern fearless_simd=libfearless_simd.rlib "$name.rs"
    "$fork/bin/aeneas" -backend lean -checks -no-progress-bar -all-computable \
        -sequential -dest . "$name.llbc"
done

python3 "$root/scripts/model-simd-aeneas.py"
cp "$root"/verification/aeneas/Simd*.lean .
if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' *.lean; then
    exit 1
fi
for mod in Kernels Hash Masks SimdStd Callers SimdScan SimdGdb SimdMasks \
    SimdCommon SimdCoff SimdArchive SimdMerge; do
    "$lean" -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a proofs.log
done
for theorem in Scan.scanners Gdb.equivalent MaskProofs.{directives,merge,archive32,archive64} \
    Coff.plain Archive.offsets Merge.block Merge.scan; do
    grep -Fxq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" proofs.log
done
