#!/usr/bin/env bash
set -euo pipefail
umask 077
if (( $# < 2 )); then
    echo "usage: bash run.sh CACHE NEW_OUTPUT [EXACT_CPV ...]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/stage.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config recaptured
# Use a local daemon and an empty client configuration, even for import and cleanup.
offline_docker() {
    env -i PATH="$PATH" HOME="$out/docker-config" docker --config "$out/docker-config" \
        --host=unix:///var/run/docker.sock "$@"
}
image=$(python3 -B filter.py "$cache/base.tar" | offline_docker import -)
trap 'offline_docker image rm "$image" >/dev/null' EXIT

capture() (
    seed=$1
    dest="recaptured/$seed"
    echo "Starting $seed"
    id=$(offline_docker create --pull=never --network none --hostname corpus --pids-limit 512 \
        "$image" /bin/bash -lc 'bash /seed/guest.sh')
    trap 'offline_docker rm -f "$id" >/dev/null' EXIT
    format='{{.HostConfig.NetworkMode}} {{len .Mounts}} {{len .Config.Env}}'
    isolation=$(offline_docker inspect --format "$format" "$id")
    echo "Network, mounts, configured environment: $isolation"
    [[ $isolation == "none 0 0" ]]
    offline_docker cp tree "$id:/gentoo"
    offline_docker cp "$seed" "$id:/seed"
    echo "$isolation" > "$seed/isolation"
    status=0
    offline_docker start -a "$id" > "$seed/build.log" 2>&1 || status=$?
    echo "$status" > "$seed/worker.status"
    mkdir "$dest"
    offline_docker cp "$id:/corpus/." "$dest/" || status=1
    if ((status)); then
        echo "$seed failed, see $out/$seed/build.log" >&2
        exit "$status"
    fi
    python3 -B "$here/verify.py" "$seed/retry.json" "$dest" | tee "$seed/evidence.json"
)

failed=0
for seed in *__*; do
    capture "$seed" &
    wait "$!" || failed=1
done
exit "$failed"
