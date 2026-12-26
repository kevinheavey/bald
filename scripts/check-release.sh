#!/usr/bin/env bash
# Shared by full worker checks and Linux workspace CI.
set -uo pipefail
cd "$(git rev-parse --show-toplevel)" || exit 1

echo "check-release: cargo clippy --release --workspace --all-targets"
clippy=$(cargo clippy --release --workspace --all-targets --locked 2>&1)
status=$?
if ((status != 0)) || grep -qE '^(warning|error)' <<<"$clippy"; then
    grep -E '^(warning|error)' -A8 <<<"$clippy" | head -80 >&2
    exit 1
fi
# Clippy does not see the programs of the proof tests. This reads what it left.
echo "check-release: check-proof-probes"
python3 scripts/check-proof-probes.py || exit 1
# Nor does it see cfg(kani).
echo "check-release: check-kani-compile"
python3 scripts/check-kani-compile.py || exit 1
