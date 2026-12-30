#!/usr/bin/env bash
# Offline builds and reference replays. See README.md for the separate fetch.
set -euo pipefail
umask 077
usage() {
    echo "bash run.sh CACHE NEW_OUT [--replay CAPTURES] [CATEGORY/PF ...]" >&2
    exit 2
}
(( $# >= 2 )) || usage
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
captures=
if [[ ${1:-} == --replay ]]; then
    (( $# >= 2 )) || usage
    captures=$(realpath "$2")
    [[ -d $captures ]] || usage
    shift 2
fi
for cpv in "$@"; do [[ $cpv != -* ]] || usage; done
[[ ! -e $out ]] || { echo "Output directory must be new" >&2; exit 2; }
unset DOCKER_CONTEXT DOCKER_TLS DOCKER_TLS_VERIFY DOCKER_CERT_PATH DOCKER_AUTH_CONFIG DOCKER_CUSTOM_HEADERS
export DOCKER_HOST=${DOCKER_HOST:-unix:///var/run/docker.sock}
[[ $DOCKER_HOST == unix:///* ]] || { echo "Local Docker socket required" >&2; exit 1; }

python3 -B "$here/stage.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config evidence
export DOCKER_CONFIG="$out/docker-config"

id=
image=
stop_guest() {
    if [[ -n $id ]]; then
        docker rm -f "$id" >/dev/null
        id=
    fi
}
cleanup() {
    stop_guest
    if [[ -n $image ]]; then docker image rm "$image" >/dev/null; fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
image=$(python3 -I "$cache/filter.py" "$cache/base.tar" | docker import -)

start_guest() {
    id=$(docker create --pull never --network none --hostname corpus --pids-limit 512 \
        --memory 6g --security-opt no-new-privileges "$image" /bin/bash -lc 'sleep 7200')
    [[ $(docker inspect --format '{{.HostConfig.NetworkMode}} {{len .Mounts}}' "$id") == "none 0" ]]
    docker start "$id" >/dev/null
}

failed=0
seeds=(*__*)
if [[ -z $captures ]]; then
    captures=$out/recaptured
    mkdir "$captures"
    for seed in "${seeds[@]}"; do
        echo "Building $(cat "$seed/build/packages")"
        start_guest
        docker exec "$id" mkdir -p /var/db/repos/gentoo
        docker cp tree/. "$id:/var/db/repos/gentoo/"
        docker cp "$seed/build" "$id:/seed"
        docker cp "$here/guest.sh" "$id:/seed/guest.sh"
        rc=0
        docker exec "$id" /bin/bash -lc 'exec bash /seed/guest.sh' >"$seed/build.log" 2>&1 || rc=$?
        echo "$rc" >"$seed/build.exit"
        if (( rc )); then
            echo "Build exit $rc, see $out/$seed/build.log" >&2
            failed=1
        else
            echo "Compiled $seed"
        fi
        docker cp "$id:/corpus" "$captures/$seed" || failed=1
        stop_guest
    done
fi

# Use a clean base without the builders' files or installed GPKGs.
start_guest
docker exec "$id" mkdir /worker
for tool in "$here/verify.py" "$here/../../check_capture.py" "$here/../../../replay.py"; do
    docker cp "$tool" "$id:/worker/"
done
for seed in "${seeds[@]}"; do
    if [[ ! -d $captures/$seed || -L $captures/$seed ]]; then
        echo "Missing capture for $seed" >&2
        failed=1
        continue
    fi
    echo "Replaying $(cat "$seed/build/packages")"
    docker cp "$captures/$seed" "$id:/$seed"
    docker cp "$seed/plan.json" "$id:/worker/$seed.json"
    if ! docker exec "$id" /usr/bin/python3 -I -B /worker/verify.py "$seed" \
        >"evidence/$seed.json"; then
        echo "Verification failed for $seed" >&2
        failed=1
    fi
done
exit "$failed"
