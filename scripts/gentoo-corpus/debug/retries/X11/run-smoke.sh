#!/bin/bash
set -euo pipefail
here=$(dirname "$0")
status=0
while read -r cpv; do
    echo "Testing $cpv"
    tar -C "$1/$cpv" -cf - . | docker run --pull=never --rm -i --network none \
        --cap-drop=ALL --security-opt=no-new-privileges --user 65534:65534 \
        --pids-limit 256 "$2" bash -c "$(cat "$here/smoke.sh")" bash "$cpv" ||
        { echo "Failed $cpv" >&2; status=1; }
done < "$here/packages"
exit "$status"
