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
    docker start "$id" >/dev/null
    docker exec "$id" mkdir -p /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp "$seed" "$id:/seed"
    docker cp "$here/guest.sh" "$id:/seed/guest.sh"
    docker cp "$here/check_video.py" "$id:/seed/check_video.py"
    docker cp "$here/inputs.json" "$id:/seed/inputs.json"
    dest="recaptured/$seed"
    mkdir -p "$dest"
    cp "$seed/retry.json" "$dest/"
    if ! docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1; then
        failed=1
        tail -40 "$dest/build.log" >&2
    fi
    docker cp "$id:/corpus/." "$dest/" || failed=1
    if [[ -f $dest/final.json ]]; then
        cat "$dest/final.json"
        python3 -B "$here/audit_video.py" "$dest" || failed=1
    else
        failed=1
    fi
    docker rm -f "$id" >/dev/null
    id=
done
exit "$failed"
