#!/usr/bin/env bash
# Shared by full worker checks and Linux workspace CI.
set -uo pipefail
cd "$(git rev-parse --show-toplevel)" || exit 1

echo "check-release: cargo clippy --release --workspace --all-targets"
# Use the locked Clippy run's JSON artifacts for the probes too.
exec python3 scripts/check-proof-probes.py --release-check
