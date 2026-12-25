#!/usr/bin/env bash
# Re-extract Bald's SIMD code with the pinned Aeneas fork and check the Lean proofs.
set -euo pipefail
if [[ -n ${FEARLESS_SIMD_ARCHIVE:-} ]]; then
    FEARLESS_SIMD_ARCHIVE=$(realpath -e "$FEARLESS_SIMD_ARCHIVE")
fi
if [[ -n ${RUSTC_HASH_ARCHIVE:-} ]]; then
    RUSTC_HASH_ARCHIVE=$(realpath -e "$RUSTC_HASH_ARCHIVE")
fi
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "${1:?usage: check-simd-aeneas.sh PATH_TO_BUILT_AENEAS_FORK}" && pwd)
pin=e52ed4885e759079d4f0911998c1859ec3dd2b50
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
rustc -vV | grep -Fx 'host: x86_64-unknown-linux-gnu'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
export LEAN_PATH="$out:$libs"
extract_crate() {
    local name=$1 version=$2 sha=$3 archive=${4:-$out/$1-$2.crate}
    python3 - "$root/Cargo.lock" "$name" "$version" "$sha" <<'PY'
import sys
import tomllib
_, lock, name, version, sha = sys.argv
with open(lock, "rb") as src:
    pins = [(p["version"], p.get("checksum")) for p in tomllib.load(src)["package"] if p["name"] == name]
if pins != [(version, sha)]:
    raise SystemExit(f"Review SIMD verification for the new {name} version")
PY
    if [[ ! -f "$archive" ]]; then
        curl -fsSL --retry 3 "https://static.crates.io/crates/$name/$name-$version.crate" -o "$archive"
    fi
    echo "$sha  $archive" | sha256sum -c -
    tar xzf "$archive"
}

extract_crate fearless_simd 1.3.0 6a7107516a8be9a4ffe92495f3dbfe04348be0ad18f17c67a1d846511f99e599 \
    "${FEARLESS_SIMD_ARCHIVE:-}"
extract_crate rustc-hash 2.1.3 6b1e7f9a428571be2dc5bc0505c13fb6bf936822b894ec87abf8a08a4e51742d \
    "${RUSTC_HASH_ARCHIVE:-}"
rustc --crate-type rlib --crate-name fearless_simd --edition 2024 --cfg 'feature="std"' \
    "fearless_simd-1.3.0/src/lib.rs" -o libfearless_simd.rlib
python3 "$root/scripts/extract-simd-aeneas.py" "$root"
jobs=${LEAN_NUM_THREADS:-3}
export fork
printf '%s\n' kernels hash masks callers lanes rank keyed |
    xargs -P "$jobs" -n 1 bash -euo pipefail -c '
        name=$1
        "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot "$(rustc --print sysroot)" --dest-file "$name.llbc" -- \
            --crate-name "$name" --crate-type lib --edition 2024 --cfg "feature=\"simd\"" -A dead_code \
            --extern fearless_simd=libfearless_simd.rlib "$name.rs"
        "$fork/bin/aeneas" -backend lean -checks -no-progress-bar -all-computable \
            -sequential -abort-on-error -strict-joins -filter-trait-methods -dest . "$name.llbc"
    ' _

cp "$root"/verification/aeneas/Simd*.lean .
if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' *.lean; then
    exit 1
fi
: > proofs.log
python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" --log proofs.log \
    --flag=-DwarningAsError=true \
    Kernels Hash Masks Lanes Rank Keyed Callers SimdScan SimdWord SimdGdb SimdMasks \
    SimdCommon SimdCoff SimdArchive SimdMerge SimdMergeHash SimdWide SimdXxh SimdRank SimdKey
for theorem in Scan.scanners WordScan.first Gdb.equivalent MaskProofs.{directives,merge,archive32,archive64} \
    Coff.plain Archive.offsets Merge.block Merge.scan Merge.equivalent Wide.ends Xxh.{accumulation,scrambling,copyCoverage} Rank.correct Key.{word,invalid}; do
    grep -Fxq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" proofs.log
done
