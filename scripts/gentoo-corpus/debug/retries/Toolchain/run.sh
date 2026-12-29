#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/stage.py" "$cache" "$@" --stage "$out"
cd "$out"
image=$(python3 filter.py "$cache/base.tar" | docker import -)
trap 'docker image rm "$image" >/dev/null' EXIT
capture() (
    set -e
    seed=$1
    dest="recaptured/$seed"
    mkdir -p "$dest"
    cpv=$(cat "$seed/packages")
    echo "Building $cpv"
    id=$(docker create --network none --pids-limit 512 --hostname corpus "$image" /bin/bash -lc 'sleep 7200')
    trap 'docker rm -f "$id" >/dev/null' EXIT
    docker start "$id" >/dev/null
    docker exec "$id" mkdir -p /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp "$seed" "$id:/seed"
    docker cp "$here/guest.sh" "$id:/seed/guest.sh"
    docker cp "$here/../../check_capture.py" "$id:/seed/"
    docker cp "$here/../../../replay.py" "$id:/seed/"
    docker cp "$here/verify.py" "$id:/seed/"
    docker cp "$here/inputs.json" "$id:/seed/"
    result=0
    docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1 || result=1
    if (( result == 0 )); then
        docker exec "$id" python3 -B /seed/verify.py "$cpv" >"$dest/producer.json" 2>"$dest/verify.log" || result=1
    fi
    docker cp "$id:/corpus/." "$dest/" || result=1
    echo "$cpv result=$result"
    exit "$result"
)
pids=()
for seed in *__*; do
    capture "$seed" &
    pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
exit "$failed"
