#!/usr/bin/env bash
# Build the Lean programs that check ELF links into the directory $1.
# They are LinkReferenceCaptureMain for captures and LinkReferenceCompare for commands.
# See clanker-docs/system-link.md#comparing-other-linkers.
set -euo pipefail
(( $# == 1 )) || { echo "usage: $0 DIRECTORY" >&2; exit 2; }
mkdir -p "$1"
out=$(cd "$1" && pwd)
root=$(cd "$(dirname "$0")/.." && pwd)
tools=(LinkReferenceCaptureMain LinkReferenceCompare)
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
cd "$root/verification"
"$root/scripts/check-lean-version.sh"
LEAN_PATH="$work" python3 "$root/scripts/compile-lean.py" --deps --opt 1 "${tools[@]}" "${tools[@]/#/--exe=}"
for tool in "${tools[@]}"; do
    # A new file, in case the old one is running.
    cp "$work/$tool" "$out/$tool.new"
    mv "$out/$tool.new" "$out/$tool"
done
