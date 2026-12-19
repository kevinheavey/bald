#!/bin/bash
# Hand fixes the merge tool cannot derive. Usage: fixups.sh TREE
set -euo pipefail
cd "$1"
# A merged crate's new serde_json dev-dependency makes this sum's type ambiguous.
grep -rl 'referenced.iter().map(|w| w.count_ones()).sum());' crates | while read -r f; do
  sed -i 's/referenced.iter().map(|w| w.count_ones()).sum());/referenced.iter().map(|w| w.count_ones()).sum::<u32>());/' "$f"
done
