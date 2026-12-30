#!/usr/bin/env bash
# Offline only. Each target gets a fresh copy of the verified Gentoo base.
set -euo pipefail
umask 077
if (( $# < 2 )); then
    echo "usage: run.sh CACHE NEW_OUTPUT [EXACT_CPV ...]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/gtk_widgets.py" "$cache" "$@" --stage "$out"
mkdir "$out"/{docker,logs,recaptured,evidence}
docker_local() {
    env -i PATH="$PATH" docker --config "$out/docker" --host unix:///var/run/docker.sock "$@"
}

image=
id=
cleanup() {
    if [[ -n $id ]]; then docker_local rm -f "$id" >/dev/null; fi
    if [[ -n $image ]]; then docker_local image rm "$image" >/dev/null; fi
}
trap cleanup EXIT
image=$(python3 -I "$cache/filter.py" "$cache/base.tar" | docker_local import -)
failed=0
for seed in "$out"/seeds/*; do
    tag=${seed##*/}
    cpv=$(cat "$seed/packages")
    echo "Building $cpv"
    id=$(docker_local create --pull never --network none --hostname corpus --pids-limit 512 \
        --memory 6g --security-opt no-new-privileges "$image" \
        /bin/bash -lc 'timeout 30m bash /seed/guest.sh')
    isolation=$(docker_local inspect -f '{{.HostConfig.NetworkMode}} {{len .Mounts}} {{len .Config.Env}}' "$id")
    [[ $isolation == "none 0 0" ]] || { echo "Unexpected container configuration" >&2; exit 1; }
    docker_local cp "$seed" "$id:/seed"
    log=$out/logs/$tag.log
    root=$out/recaptured/$tag
    echo "Network, mounts, forwarded environment: $isolation" > "$log"
    status=0
    docker_local start -a "$id" >> "$log" 2>&1 || status=$?
    state=$(docker_local inspect -f '{{.State.Status}} {{.State.ExitCode}}' "$id")
    echo "Guest $state, Docker client exit $status" >> "$log"
    [[ $state == "exited 0" ]] || status=1
    docker_local cp "$id:/corpus" "$root" 2>>"$log" || status=1
    docker_local rm -f "$id" >/dev/null
    id=
    report=$out/evidence/$tag.json
    if (( status == 0 )) &&
       python3 -B "$here/verify_widgets.py" "$root" "$seed" > "$report.partial" 2>>"$log"; then
        mv "$report.partial" "$report"
        echo "Verified $cpv"
    else
        echo "Failed $cpv, see $log" >&2
        failed=1
    fi
done
exit "$failed"
