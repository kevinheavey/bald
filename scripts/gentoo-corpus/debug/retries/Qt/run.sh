#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/retry_qt.py" "$cache" "$@" --stage "$out"
cd "$out"
image=$(python3 filter.py "$cache/base.tar" | docker import -)
trap 'docker image rm "$image" >/dev/null' EXIT

capture() (
    seed=$1
    dest="recaptured/$seed"
    mkdir -p "$dest"
    id=$(docker create --network none --hostname corpus --pids-limit 512 \
        "$image" /bin/bash -lc 'sleep 7200')
    trap 'docker rm -f "$id" >/dev/null' EXIT
    docker start "$id" >/dev/null
    docker exec "$id" mkdir -p /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp "$seed" "$id:/seed"
    docker cp "$here/guest.sh" "$id:/seed/guest.sh"
    status=0
    docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1 || status=$?
    docker cp "$id:/corpus/." "$dest/" || status=1
    if (( status )); then
        tail -40 "$dest/build.log" >&2
        exit "$status"
    fi
    python3 -B "$here/check_qt.py" "$seed/retry.json" "$dest"
)

pids=()
for seed in *__*; do
    capture "$seed" &
    pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
exit "$failed"
