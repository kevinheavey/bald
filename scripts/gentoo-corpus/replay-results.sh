#!/bin/sh
# Reference-replay every finished package under RESULTS that has no
# replay-ref.json yet.  A package whose replay fails is skipped with its error
# in replay-ref.err (delete that file to retry it).
# Usage: replay-results.sh RESULTS [JOBS]
set -eu
results=$1
jobs=${2:-32}
here=$(dirname "$0")
for pkg in "$results"/pkgs/*/; do
	[ -f "$pkg/done.json" ] || continue
	[ -f "$pkg/replay-ref.json" ] && continue
	[ -f "$pkg/replay-ref.err" ] && continue
	dirs=""
	for d in "$pkg"records/links-lld "$pkg"records/links-bfd; do
		[ -d "$d" ] && dirs="$dirs $d"
	done
	if [ -z "$dirs" ]; then
		echo '[]' > "$pkg/replay-ref.json"
		continue
	fi
	# shellcheck disable=SC2086
	if ! "$here/replay.py" --linker ref --compare-bytes --jobs "$jobs" \
		--json "$pkg/replay-ref.json.tmp" $dirs > "$pkg/replay-ref.summary" 2> "$pkg/replay-ref.err.tmp"; then
		mv "$pkg/replay-ref.err.tmp" "$pkg/replay-ref.err"
		echo "$(basename "$pkg") replay failed, see replay-ref.err" >&2
		continue
	fi
	rm -f "$pkg/replay-ref.err.tmp"
	mv "$pkg/replay-ref.json.tmp" "$pkg/replay-ref.json"
	echo "$(basename "$pkg") $(cat "$pkg/replay-ref.summary")"
done
