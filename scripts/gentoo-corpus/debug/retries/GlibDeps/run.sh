#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/stage.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config
export DOCKER_CONFIG="$out/docker-config"
image=$(python3 -I "$cache/filter.py" "$cache/base.tar" | docker import -)
id=
cleanup() {
    if [[ -n $id ]]; then docker rm -f "$id" >/dev/null; fi
    docker image rm "$image" >/dev/null
}
trap cleanup EXIT
failed=0
for seed in *__*; do
    cpv=$(cat "$seed/packages")
    echo "Building $cpv"
    dest="results/$cpv"
    mkdir -p "$dest"
    id=$(docker create --network none --hostname corpus --pids-limit 512 --memory 6g \
        --security-opt no-new-privileges "$image" /bin/bash -lc 'sleep 3600')
    docker start "$id" >/dev/null
    docker exec "$id" mkdir -p /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp "$seed" "$id:/seed"
    docker cp "$here/guest.sh" "$id:/seed/guest.sh"
    if ! docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1; then
        echo "Failed $cpv, see $out/$dest/build.log" >&2
        failed=1
    elif docker cp "$id:/corpus" "$dest/corpus"; then
        python3 -B "$here/verify.py" "$dest/corpus" "$cpv" >"$dest/evidence.json" || failed=1
    else
        failed=1
    fi
    docker rm -f "$id" >/dev/null
    id=
done
exit "$failed"
