#!/bin/sh
# See scripts/proofs/README.md for the proof bounds and prerequisites.
set -eu
cd "$(dirname "$0")/.."
result=$(z3 scripts/proofs/regular-window-bounds.smt2)
if [ "$result" != unsat ]; then
    echo "The window-bounds implication was not proved: $result" >&2
    exit 1
fi
exec cargo kani -p bald-output-patch-windows --tests \
    --harness regular_window_geometry --harness copy_preserves_protected_bytes
