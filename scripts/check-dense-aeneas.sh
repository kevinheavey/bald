#!/usr/bin/env bash
# Check dense interval storage in both overflow modes.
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
python3 "$root/scripts/aeneas-cases.py" --lean "$lean" --libs "$libs" --fork "$fork" \
    --crate dense --source "$root/crates/bald-ragged-table/src/dense.rs" \
    --catalog "$root/scripts/dense-aeneas-mutations.tsv" \
    --observations DenseCases --open Ragged.DenseCases --namespace Ragged.Dense \
    --modules DenseWidth DenseAccess DenseInit DensePut DenseFrame DenseHistory \
    --theorems diff width address get miss empty bounds fresh.empty insert remove \
        unchanged sameDomain frame erase step history isolation \
    --cases MEM10 MEM10.span MEM10.width MEM10.fill MEM10.base MEM10.index MEM10.read \
        MEM10.replace MEM10.store MEM10.delete MEM10.keep
