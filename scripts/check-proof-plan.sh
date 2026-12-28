#!/usr/bin/env bash
# Check the proof roadmap, CLI coverage and native fault catalog.
# lean-proofs.yml's audit job and check-before-commit.sh both run this.
set -uo pipefail
cd "$(dirname "$0")/.."

checks=(
    "check-proof-roadmap.py --open"
    check-cli-proof-coverage.py
    "check-composition-faults.py --check"
    test_composition_faults.py
)
logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT
pids=()
for i in "${!checks[@]}"; do
    # Unquoted, to split off the option.
    python3 scripts/${checks[$i]} >"$logs/$i" 2>&1 &
    pids+=($!)
done
failed=()
for i in "${!pids[@]}"; do
    if ! wait "${pids[$i]}"; then
        failed+=("${checks[$i]}")
    fi
    cat "$logs/$i"
done
if ((${#failed[@]})); then
    printf 'check-proof-plan: FAILED: %s\n' "${failed[@]}" >&2
    exit 1
fi
