#!/bin/bash
# A new offline guest per CPV and a clean copy of the same base for verification.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
mode=retry
case ${1:-} in
    --baseline|--gnu17) mode=${1#--}; shift ;;
esac
if (( $# < 2 )); then
    echo "Usage: bash run.sh [--baseline|--gnu17] CACHE NEW_OUTPUT [CPV ...]" >&2
    exit 2
fi
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/prepare.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config logs recaptured evidence
local_docker() {
    env -i PATH="$PATH" HOME="$out/docker-config" DOCKER_CONFIG="$out/docker-config" \
        docker --host=unix:///var/run/docker.sock "$@"
}
id=
image=
cleanup() {
    local rc=$?
    if [[ -n $id ]]; then local_docker rm -f "$id" >/dev/null || rc=1; fi
    if [[ -n $image ]]; then local_docker image rm "$image" >/dev/null || rc=1; fi
    exit "$rc"
}
trap cleanup EXIT
image=$(python3 -I "$cache/filter.py" "$cache/base.tar" | local_docker import -)
start_guest() {
    id=$(local_docker create --pull=never --network none --hostname corpus --pids-limit 512 \
        --memory 4g --security-opt no-new-privileges "$image" /bin/bash -c 'sleep 1800')
    test "$(local_docker inspect -f '{{.HostConfig.NetworkMode}} {{len .Mounts}}' "$id")" = 'none 0'
    local_docker start "$id" >/dev/null
}

failed=0
success=()
for seed in *__*; do
    cpv=$(cat "$seed/packages")
    echo "Building $cpv ($mode)"
    start_guest
    local_docker exec "$id" mkdir -p /var/db/repos/gentoo
    local_docker cp tree/. "$id:/var/db/repos/gentoo/"
    local_docker cp "$seed" "$id:/seed"
    local_docker cp "$here/guest.sh" "$id:/seed/guest.sh"
    if local_docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh "$1"' bash "$mode" \
        >"logs/$seed.log" 2>&1; then
        local_docker cp "$id:/corpus" "recaptured/$seed"
        success+=("$seed")
    else
        echo "Failed $cpv, see $out/logs/$seed.log" >&2
        local_docker cp "$id:/corpus" "recaptured/$seed" || true
        failed=1
    fi
    local_docker rm -f "$id" >/dev/null
    id=
done

if (( ${#success[@]} )); then
    start_guest
    mkdir tools
    cp "$here/inputs.json" "$here/verify.py" "$here/../../check_capture.py" \
        "$here/../../../replay.py" tools/
    local_docker cp tools "$id:/review"
    for seed in "${success[@]}"; do
        cpv=$(cat "$seed/packages")
        local_docker cp "recaptured/$seed" "$id:/$seed"
        if local_docker exec "$id" python3 -B /review/verify.py "/$seed" "$cpv" \
            >"evidence/$seed.part" 2>"logs/$seed.verify.log"; then
            mv "evidence/$seed.part" "evidence/$seed.json"
            echo "Verified $cpv"
        else
            echo "Rejected $cpv, see $out/logs/$seed.verify.log" >&2
            failed=1
        fi
    done
fi
exit "$failed"
