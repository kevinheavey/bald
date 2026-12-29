#!/bin/bash
# Run serially on a disposable Docker worker.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/retry.py" "$cache" "$@" --stage "$out"
cd "$out"
image=$(python3 filter.py "$cache/base.tar" | docker import -)
trap 'docker image rm "$image" >/dev/null' EXIT
failed=0
for seed in dev-ml__*; do
    if ! bash "$here/build.sh" "$image" "$seed" ||
       ! python3 -B "$here/evidence.py" "results/$seed"; then
        echo "$seed failed, see $out/results/$seed" >&2
        failed=1
    fi
done
exit "$failed"
