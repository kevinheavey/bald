#!/usr/bin/env bash
# CACHE and the fresh OUT live in private scratch outside Git.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
usage() {
    echo 'Usage: bash run.sh [--replay-from RECAPTURED] CACHE OUT [CPV...] [--source-tools]' >&2
    exit 2
}
previous=
if [[ ${1:-} == --replay-from ]]; then
    (( $# >= 4 )) || usage
    previous=$(realpath "$2")
    shift 2
fi
(( $# >= 2 )) || usage
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/stage.py" "$cache" "$@" --stage "$out"

# No registry access, inherited client proxy configuration or remote daemon.
export DOCKER_CONFIG="$out/docker"
mkdir "$DOCKER_CONFIG" "$out/checker" "$out/recaptured"
unset DOCKER_CONTEXT DOCKER_TLS DOCKER_TLS_VERIFY DOCKER_CERT_PATH DOCKER_AUTH_CONFIG
export DOCKER_HOST=${DOCKER_HOST:-unix:///var/run/docker.sock}
[[ $DOCKER_HOST == unix:///* ]] || { echo 'A local Docker socket is required' >&2; exit 2; }
cp "$here/guest.sh" "$out/"
cp "$here/verify.py" "$here/../../check_capture.py" "$here/../../../replay.py" "$out/checker/"
cp "$here/../../../ld-capture.py" "$out/checker/ld_capture.py"
cd "$out"
image=$(python3 -I filter.py "$cache/base.tar" | docker import -)
trap 'docker image rm "$image" >/dev/null' EXIT
trap 'exit 130' INT TERM

new_guest() {
    id=$(docker create --network none --pull never --hostname corpus --pids-limit 512 \
        --security-opt=no-new-privileges "$image" /bin/bash -lc "$1")
    [[ $(docker inspect --format '{{.HostConfig.NetworkMode}} {{len .Mounts}}' "$id") == 'none 0' ]]
}

remove_guest() {
    if [[ -n $id ]]; then
        docker rm -f "$id" >/dev/null
        id=
    fi
}

retry() {
    id=
    trap remove_guest EXIT
    dest="recaptured/$seed"
    mkdir "$dest"
    if [[ -z $previous ]]; then
        echo "Building $seed"
        new_guest 'exec bash /guest.sh'
        docker cp tree.tar "$id:/tree.tar"
        docker cp "$seed" "$id:/seed"
        docker cp guest.sh "$id:/guest.sh"
        status=0
        docker start -a "$id" >"$dest/build.log" 2>&1 || status=$?
        if ((status)) || [[ $(docker inspect -f '{{.State.ExitCode}}' "$id") != 0 ]]; then
            echo "Failed $dest/build.log" >&2
            return 1
        fi
        # Never extract the guest's filesystem on the host.
        docker cp "$id:/corpus/." - >"$dest/capture.tar"
        remove_guest
        capture="$dest/capture.tar"
    else
        capture="$previous/$seed/capture.tar"
    fi

    [[ -f $capture && ! -L $capture && -s $capture ]]
    echo "Replaying $seed"
    new_guest 'exec python3 -I /checker/verify.py'
    docker cp checker "$id:/checker"
    docker cp "$seed/retry.json" "$id:/retry.json"
    docker cp "$capture" "$id:/capture.tar"
    status=0
    docker start -a "$id" >"$dest/report.part" 2>"$dest/verify.log" || status=$?
    if ((status)) || [[ $(docker inspect -f '{{.State.ExitCode}}' "$id") != 0 ]]; then
        echo "Failed $dest/verify.log" >&2
        return 1
    fi
    remove_guest
    python3 -I - "$dest/report.part" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
if not r["ok"]:
    sys.exit(1)
shipped = sum(l["role"] == "shipped" for l in r["links"])
print(r["cpv"], shipped, "shipped,", len(r["links"]) - shipped, "test links identical,",
      len(r["objects"]), "distinct debug objects")
PY
    mv "$dest/report.part" "$dest/report.json"
}

failed=0
for seed in media-gfx__*; do
    set +e
    (set -e; retry)
    status=$?
    set -e
    if ((status)); then
        echo "Retry failed for $seed. See $out/recaptured/$seed" >&2
        failed=1
    fi
done
exit "$failed"
