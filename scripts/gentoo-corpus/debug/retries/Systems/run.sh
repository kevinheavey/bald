#!/usr/bin/env bash
# All package operations happen inside one networkless guest per CPV.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 "$here/retry.py" "$cache" "$@" --stage "$out"
cd "$out"
image=$(python3 filter.py "$cache/base.tar" | docker import -)
id=
cleanup() {
    if [[ -n $id ]]; then docker rm -f "$id" >/dev/null; fi
    docker image rm "$image" >/dev/null
}
trap cleanup EXIT
failed=0
for seed in *__*; do
    cpv=$(cat "$seed/packages")
    echo "Capturing $cpv"
    id=$(docker create --network none --hostname corpus --pids-limit 512 "$image" /bin/bash -lc 'sleep 7200')
    test "$(docker inspect --format '{{.HostConfig.NetworkMode}} {{len .Mounts}}' "$id")" = "none 0"
    docker start "$id" >/dev/null
    docker exec "$id" mkdir -p /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp "$seed" "$id:/seed"
    docker cp "$here/guest.sh" "$id:/seed/guest.sh"
    dest="recaptured/$seed"
    mkdir -p "$dest"
    cp "$seed/retry.json" "$dest/"
    if ! docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1; then
        failed=1
        tail -40 "$dest/build.log" >&2
    fi
    docker cp "$id:/corpus/." "$dest/" || failed=1
    if python3 "$here/check_capture.py" "$dest" >"$dest/evidence.tmp"; then
        mv "$dest/evidence.tmp" "$dest/evidence.json"
    else
        failed=1
    fi
    docker rm -f "$id" >/dev/null
    id=
done
exit "$failed"
