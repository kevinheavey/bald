#!/usr/bin/env bash
# One disposable networkless root per game. Never run guest programs locally.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/stage.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config
image=$(python3 -B filter.py "$cache/base.tar" | docker import -)
trap 'docker image rm "$image" >/dev/null' EXIT

capture() (
    set -euo pipefail
    seed=$1
    dest="recaptured/$seed"
    mkdir -p "$dest"
    echo "Starting $seed"
    id=$(docker --config "$out/docker-config" create --pull=never --network none --hostname corpus --pids-limit 512 "$image" /bin/bash -lc 'sleep 7200')
    trap 'docker rm -f "$id" >/dev/null' EXIT
    docker start "$id" >/dev/null
    docker exec "$id" mkdir -p /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp "$seed" "$id:/seed"
    docker cp "$here/guest.sh" "$id:/seed/guest.sh"
    result=0
    docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1 || result=1
    docker cp "$id:/corpus/." "$dest/" || result=1
    if ((result)); then
        tail -20 "$dest/build.log" >&2
        exit 1
    fi
    python3 -B "$here/verify.py" "$seed/retry.json" "$dest"
)

failed=0
running=0
for seed in *__*; do
    capture "$seed" &
    running=$((running + 1))
    if (( running >= ${JOBS:-1} )); then
        wait -n || failed=1
        running=$((running - 1))
    fi
done
while ((running)); do
    wait -n || failed=1
    running=$((running - 1))
done
exit "$failed"
