#!/usr/bin/env bash
# One mount-free, offline container per compile, including its dependencies.
set -euo pipefail
umask 077
if (( $# < 2 )); then
    echo "usage: bash run.sh CACHE NEW_OUTPUT [CATEGORY/PF ...]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/stage.py" --stage "$out" -- "$cache" "$@"
cd "$out"
mkdir docker-config logs recaptured evidence
# Exclude proxy defaults, client credentials and remote Docker contexts.
local_docker() {
    env -i PATH="$PATH" DOCKER_CONFIG="$out/docker-config" \
        docker --host=unix:///var/run/docker.sock "$@"
}

image=
id=
cleanup() {
    if [[ -n $id ]]; then local_docker rm -f "$id" >/dev/null; fi
    if [[ -n $image ]]; then local_docker image rm "$image" >/dev/null; fi
}
trap cleanup EXIT

new_guest() {
    local isolation
    id=$(local_docker create --pull=never --network=none --hostname=corpus --pids-limit=512 \
        --memory=6g --security-opt=no-new-privileges "$@")
    isolation=$(local_docker inspect -f '{{.HostConfig.NetworkMode}} {{len .Mounts}} {{len .Config.Env}}' "$id")
    [[ $isolation == 'none 0 0' ]] || { echo "Unexpected Docker configuration: $isolation" >&2; exit 1; }
}

image=$(python3 -I "$cache/filter.py" "$cache/base.tar" | local_docker import -)
failed=0
captured=()
for seed in *__*; do
    cpv=$(cat "$seed/packages")
    echo "Building $cpv"
    new_guest "$image" /bin/bash -lc 'bash /seed/guest.sh'
    local_docker cp tree "$id:/var/db/repos/gentoo"
    local_docker cp "$seed" "$id:/seed"
    log=logs/$seed.log
    if local_docker start -a "$id" >"$log" 2>&1 && [[ $(local_docker wait "$id") == 0 ]] &&
        local_docker cp "$id:/corpus" "recaptured/$seed"; then
        captured+=("$seed")
    else
        echo "Build failed for $cpv, see $out/$log" >&2
        failed=1
    fi
    local_docker rm -f "$id" >/dev/null
    id=
done

# Inspect and replay in the original base, separate from every build root.
if (( ${#captured[@]} )); then
    mkdir proof
    cp "$here"/{compare.py,verify.py,recipe.py,inputs.json} "$here/../../check_capture.py" \
        "$here/../../../replay.py" proof/
    new_guest --cap-drop=ALL --cap-add=SYS_CHROOT "$image" /bin/sleep 3600
    # Give the capability-limited verifier its own private copies.
    tar --owner=0 --group=0 -cf - proof recaptured | local_docker cp -a - "$id:/"
    local_docker start "$id" >/dev/null
    for seed in "${captured[@]}"; do
        cpv=$(cat "$seed/packages")
        if local_docker exec "$id" /usr/bin/python3 -B /proof/compare.py "$cpv" \
            >"evidence/$seed.part" 2>>"logs/$seed.log"; then
            mv "evidence/$seed.part" "evidence/$seed.json"
            echo "Verified and replayed $cpv"
        else
            echo "Verification failed for $cpv, see $out/logs/$seed.log" >&2
            failed=1
        fi
    done
fi
exit "$failed"
