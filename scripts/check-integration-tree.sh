#!/usr/bin/env bash
# Print the staged integration tree. With a tested commit or tree, report
# all differences, exiting 0 for identical trees, 1 for changes, 2 on error.
# This compares Git content only. It never runs or waives a check.
set -euo pipefail
if [[ $# -gt 1 || ${1:-} == --help ]]; then
    echo "Usage: scripts/check-integration-tree.sh [TESTED_COMMIT_OR_TREE]"
    if [[ $# -gt 1 ]]; then exit 2; fi
    exit 0
fi
cd "$(git rev-parse --show-toplevel)" || exit 2
if ! git diff --quiet --no-ext-diff --ignore-submodules=none --; then
    echo "Resolve unstaged changes before checking the candidate." >&2
    exit 2
fi
untracked=$(git ls-files --others --exclude-standard) || exit 2
if [[ -n $untracked ]]; then
    echo "Untracked files present. Use a clean integration worktree." >&2
    exit 2
fi
candidate=$(git write-tree) || exit 2
echo "Candidate tree $candidate"
if [[ $# -eq 0 ]]; then exit 0; fi
tested=$(git rev-parse --verify --end-of-options "$1^{tree}") || exit 2
echo "Tested tree    $tested"
if [[ $candidate == "$tested" ]]; then exit 0; fi
git diff --no-ext-diff --no-textconv --no-renames --ignore-submodules=none \
    --name-status "$tested" "$candidate" -- || exit 2
exit 1
