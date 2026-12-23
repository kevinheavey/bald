#!/usr/bin/env bash
# Check the proof roadmaps, the mutation catalog and change selection.
# kani.yml's audit job and check-before-commit.sh both run this.
set -uo pipefail
cd "$(dirname "$0")/.."

checks=(
    "check-kani-roadmap.py --open"
    check-cli-proof-coverage.py
    test_kani_changes.py
    test_kani_covers.py
    "check-composition-faults.py --check"
    test_composition_faults.py
    test_kani_mutations.py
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
    printf 'check-kani-plan: FAILED: %s\n' "${failed[@]}" >&2
    exit 1
fi
