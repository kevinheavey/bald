#!/bin/bash
# Use one clean Gentoo root per target. No host files are mounted.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
python3 "$here/retry.py" "$cache" --stage "$out"
cd "$out"
image=$(python3 -I filter.py "$cache/base.tar" | docker import -)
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
    dest="recaptured/$seed"
    mkdir -p "$dest"
    id=$(docker create --network none --hostname corpus --pids-limit 512 --memory 4g \
        "$image" /bin/bash -lc 'sleep 3600')
    docker start "$id" >/dev/null
    docker exec "$id" mkdir -p /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp "$seed" "$id:/seed"
    docker cp "$here/guest.sh" "$id:/seed/guest.sh"
    if docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1; then
        docker cp "$id:/corpus/." "$dest/"
        python3 -B "$here/verify.py" "$cpv" "$dest" || failed=1
    else
        failed=1
        tail -30 "$dest/build.log" >&2
    fi
    docker rm -f "$id" >/dev/null
    id=
done
exit "$failed"
