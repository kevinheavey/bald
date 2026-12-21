#!/usr/bin/env bash
# Check WebAssembly inline operand spelling in both overflow modes.
set -euo pipefail
if (( $# != 1 )); then
    echo "usage: $0 PATH_TO_BUILT_AENEAS_FORK" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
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
sed -n '/^fn flag_only(/,/^#\[cfg(test)\]/{ /^#\[cfg(test)\]/!p; }' \
    "$root/crates/bald-wasm-args/src/spelling.rs" >"$out/spelling.rs"
python3 "$root/scripts/aeneas-cases.py" --lean "$lean" --libs "$libs" --fork "$fork" \
    --crate spelling --source "$out/spelling.rs" \
    --catalog "$root/scripts/wasm-spelling-aeneas-mutations.tsv" \
    --observations SpellCases --open Wasm.SpellCases --namespace Wasm.Spelling \
    --modules WasmText SpellMember SpellKeys SpellTable SpellValue \
    --theorems count labels allowed contains literal flags route reject unchanged joined examples \
    --cases LongOnly OneDash FullSuffix Ordinary
