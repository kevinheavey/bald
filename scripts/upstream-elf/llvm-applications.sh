#!/bin/bash
# Run from the repository root. Keep reproductions on this machine only.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
source_dir=$work/llvm-test-suite
git clone --filter=blob:none --no-checkout --depth 1 --branch llvmorg-23.1.1 \
  https://github.com/llvm/llvm-test-suite.git "$source_dir"
git -C "$source_dir" sparse-checkout set cmake tools litsupport MultiSource/Applications
git -C "$source_dir" checkout --detach HEAD

# prepare checks the exact revision and captures the final links once. The
# default benchmark mode replays them with both linkers and requires lit PASS.
uv run --managed-python --script scripts/bench-llvm-multisource.py prepare \
  --applications --source "$source_dir" --build "$work/build" --corpus "$work/corpus" --jobs 4
python3 scripts/upstream-elf/llvm.py "$1" "$work"
