#!/usr/bin/env bash
# Usage: bash run.sh CACHE NEW_RESULT [--baseline] [CPV ...]
set -euo pipefail
umask 077
if (( $# < 2 )); then
    echo "usage: bash run.sh CACHE NEW_RESULT [--baseline] [CPV ...]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
mode=()
if [[ ${1:-} == --baseline ]]; then mode=(--baseline); shift; fi
for cpv in "$@"; do
    if [[ $cpv == -* ]]; then
        echo "expected exact CPV, got $cpv" >&2
        exit 2
    fi
done
python3 -B "$here/stage.py" "$cache" "$@" --stage "$out" "${mode[@]}"
cd "$out"
mkdir docker-config checks
cp "$here"/{verify.py,inputs.json} "$here/../../check_capture.py" "$here/../../../replay.py" checks/

# A local daemon, empty client configuration and no proxy or credential forwarding.
local_docker() {
    timeout 45m env -i PATH="$PATH" DOCKER_CONFIG="$out/docker-config" \
        docker --host=unix:///var/run/docker.sock "$@"
}
id=
image=
remove_guest() {
    if [[ -n $id ]]; then local_docker rm -f "$id" >/dev/null; fi
    id=
}
cleanup() {
    remove_guest
    if [[ -n $image ]]; then local_docker image rm "$image" >/dev/null; fi
}
trap cleanup EXIT
image=$(python3 -I "$cache/filter.py" "$cache/base.tar" | local_docker import -)
guest() {
    id=$(local_docker create --network none --pull never --hostname corpus --pids-limit 512 \
        --memory 6g --security-opt no-new-privileges "$@")
    [[ $(local_docker inspect --format \
        '{{.HostConfig.NetworkMode}} {{len .Mounts}} {{len .Config.Env}}' "$id") == 'none 0 0' ]]
}
start_guest() {
    local_docker start -a "$id" &&
        [[ $(local_docker inspect --format '{{.State.ExitCode}}' "$id") == 0 ]]
}
failed=0
for seed in *__*; do
    cpv=$(cat "$seed/packages")
    echo "Building $cpv"
    dest="results/$seed"
    mkdir -p "$dest"
    guest "$image" /bin/bash -lc 'bash /seed/guest.sh'
    local_docker cp tree "$id:/tree"
    local_docker cp "$seed" "$id:/seed"
    if ! start_guest >"$dest/build.log" 2>&1; then
        echo "Failed $cpv, see $out/$dest/build.log" >&2
        failed=1
        remove_guest
        continue
    fi
    local_docker cp "$id:/corpus" "$dest/corpus"
    remove_guest

    # Inspect captured files in a clean copy of the pinned base.
    # Keep mode-0600 store objects private and run as their owner.
    guest --cap-drop ALL --user "$(id -u):$(id -g)" "$image" /bin/bash -lc \
        'exec python3 -B /checks/verify.py "$@"' bash "$cpv" /w33-capture "${mode[@]}"
    local_docker cp -a checks "$id:/checks"
    local_docker cp -a "$dest/corpus" "$id:/w33-capture"
    if start_guest >"$dest/evidence.tmp" 2>"$dest/verify.log"; then
        mv "$dest/evidence.tmp" "$dest/evidence.json"
        echo "Verified $cpv"
    else
        echo "Verification failed for $cpv, see $out/$dest/verify.log" >&2
        failed=1
    fi
    remove_guest
done
exit "$failed"
