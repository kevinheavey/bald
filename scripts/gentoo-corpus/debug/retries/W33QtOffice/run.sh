#!/usr/bin/env bash
# Prepare from the verified local cache, then give each target its own guest.
set -euo pipefail
umask 077
if (( $# < 2 )); then
    echo "Usage: bash run.sh CACHE NEW-RUN [EXACT-CPV ...]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/stage.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config
docker_local() {
    env -i PATH="$PATH" HOME="$out/docker-config" DOCKER_CONFIG="$out/docker-config" \
        docker --host=unix:///var/run/docker.sock "$@"
}

id=
image=
cleanup() {
    if [[ -n $id ]]; then docker_local rm -f "$id" >/dev/null; fi
    if [[ -n $image ]]; then docker_local image rm "$image" >/dev/null; fi
}
trap cleanup EXIT

create_guest() {
    mkdir -p "$dest"
    id=$(docker_local create --pull=never --network none --hostname corpus --pids-limit 512 \
        --memory 10g --security-opt no-new-privileges "$image" /bin/bash -lc "$1")
    docker_local inspect --format \
        'network={{.HostConfig.NetworkMode}} mounts={{len .Mounts}} env={{len .Config.Env}} privileged={{.HostConfig.Privileged}}' \
        "$id" >"$dest/isolation"
    [[ $(cat "$dest/isolation") == 'network=none mounts=0 env=0 privileged=false' ]]
}

start_guest() {
    docker_local start "$id" >/dev/null
    docker_local wait "$id" >"$dest/exit"
    docker_local logs "$id" >"$dest/build.log" 2>&1
}

image=$(python3 -I filter.py "$cache/base.tar" | docker_local import -)
failed=0
for seed in seeds/*; do
    cpv=$(cat "$seed/packages")
    echo "Building $cpv"
    dest="results/$cpv"
    create_guest 'exec bash /seed/guest.sh'
    docker_local cp tree "$id:/var/db/repos/gentoo"
    docker_local cp "$seed" "$id:/seed"
    start_guest
    if ! docker_local cp "$id:/corpus" "$dest/corpus" || [[ $(cat "$dest/exit") != 0 ]]; then
        echo "Build failed for $cpv, see $out/$dest/build.log" >&2
        failed=1
    elif python3 -B "$here/verify.py" "$seed/retry.json" "$dest/corpus" \
            >"$dest/evidence.partial" 2>"$dest/verify.log"; then
        mv "$dest/evidence.partial" "$dest/evidence.json"
        echo "Verified $cpv"
    else
        echo "Evidence rejected for $cpv, see $out/$dest/verify.log" >&2
        failed=1
    fi
    docker_local rm "$id" >/dev/null
    id=
done
(( failed == 0 )) || exit 1

# Only the verified records and store go into the replay guest. No final ELFs.
dest=replay
create_guest 'exec python3 -B /guest_replay.py'
docker_local cp "$here/guest_replay.py" "$id:/"
docker_local cp "$here/../../check_capture.py" "$id:/"
docker_local cp "$here/../../../replay.py" "$id:/"
tar -cf - results/*/*/evidence.json results/*/*/corpus/{store,records/links-bfd} | docker_local cp - "$id:/"
start_guest
if [[ $(cat "$dest/exit") != 0 ]]; then
    echo "Reference replay failed, see $out/$dest/build.log" >&2
    exit 1
fi
docker_local cp "$id:/replayed.json" "$dest/"
echo "Reference hashes matched, see $out/$dest/replayed.json"
