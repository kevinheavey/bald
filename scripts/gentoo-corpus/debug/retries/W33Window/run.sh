#!/usr/bin/env bash
# Offline only. Each build starts with a new copy of the same verified base.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/window.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config
unset DOCKER_HOST DOCKER_CONTEXT DOCKER_TLS DOCKER_TLS_VERIFY DOCKER_CERT_PATH
export DOCKER_CONFIG="$out/docker-config" DOCKER_HOST=unix:///var/run/docker.sock
image=
id=
cleanup() {
    if [[ -n $id ]]; then docker rm -f "$id" >/dev/null; fi
    if [[ -n $image ]]; then docker image rm "$image" >/dev/null; fi
}
trap cleanup EXIT
image=$(python3 -I filter.py "$cache/base.tar" | docker import -)

failed=0
for seed in x11-plugins__*; do
    cpv=$(cat "$seed/packages")
    echo "Building $cpv"
    dest="recaptured/$seed"
    mkdir -p "$dest"
    id=$(docker create --pull=never --network=none --hostname=corpus --pids-limit=512 \
        --memory=6g --security-opt=no-new-privileges "$image" /bin/bash -lc 'sleep 3600')
    isolation=$(docker inspect -f '{{.HostConfig.NetworkMode}} {{len .Mounts}} {{if .Config.Env}}env{{else}}empty{{end}}' "$id")
    test "$isolation" = 'none 0 empty'
    docker start "$id" >/dev/null
    docker exec "$id" mkdir -p /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp "$seed" "$id:/seed"
    status=0
    docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1 || status=$?
    echo "$status" >"$dest/guest.status"
    if docker cp "$id:/corpus/." "$dest/" && (( status == 0 )) && [[ -s $dest/evidence.json ]]; then
        echo "Verified $cpv"
    else
        echo "Failed $cpv, see $out/$dest/build.log" >&2
        failed=1
    fi
    docker rm -f "$id" >/dev/null
    id=
done
exit "$failed"
