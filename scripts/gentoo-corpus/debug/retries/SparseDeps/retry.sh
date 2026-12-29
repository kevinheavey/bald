#!/bin/bash
# Usage: bash retry.sh CACHE FRESH_OUTPUT [exact CPV ...]
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
mkdir "$2"
out=$(realpath "$2")
shift 2
python3 -B "$here/stage.py" --offline "$cache" "$out/seed"
cp "$here"/{inside.sh,evidence.py,direct.py} "$here/../../check_capture.py" "$here/../../../replay.py" "$out/seed/"
# Select a subset in pilot order, so CHOLMOD cannot see its own binary.
targets=()
while read -r cpv; do
    if (( $# == 0 )); then
        targets+=("$cpv")
    else
        for requested in "$@"; do
            if [[ $requested == "$cpv" ]]; then targets+=("$cpv"); break; fi
        done
    fi
done < "$out/seed/packages"
if (( $# && $# != ${#targets[@]} )); then
    echo "Specify distinct exact CPVs from $out/seed/packages" >&2
    exit 2
fi
mkdir "$out/docker"
export DOCKER_CONFIG="$out/docker"
image=$(python3 "$out/seed/filter.py" "$cache/base.tar" | docker import -)
id=
cleanup() {
    if [[ -n $id ]]; then docker rm -f "$id" >/dev/null; fi
    docker image rm "$image" >/dev/null
}
trap cleanup EXIT
id=$(docker create --network none --hostname corpus --pids-limit 512 "$image" /bin/bash -lc 'sleep 28800')
docker start "$id"
docker cp "$cache/tree.tgz" "$id:/tree.tgz"
docker cp "$out/seed" "$id:/seed"
docker exec "$id" /bin/bash -lc 'bash /seed/inside.sh setup' >"$out/setup.log" 2>&1
rc=0
for cpv in "${targets[@]}"; do
    dest="$out/${cpv#*/}"
    mkdir "$dest"
    if docker exec "$id" /bin/bash -lc 'bash /seed/inside.sh "$1"' bash "$cpv" >"$dest/build.log" 2>&1; then
        echo "$cpv passed"
    else
        echo "$cpv failed, see $dest/build.log"
        rc=1
    fi
    docker cp "$id:/corpus" "$dest/" || rc=1
done
exit "$rc"
