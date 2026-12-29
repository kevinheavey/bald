#!/bin/bash
# One offline disposable container per CPV. The image already contains the
# release tree, dependencies, configured capture shim and /seed/capture.sh.
set -euo pipefail
image=$(docker image inspect -f '{{.Id}}' "$1")
seed=$2
out=$3
cpv=$(cat "$seed/packages")
mkdir "$out"
id=$(docker create --network none --hostname corpus --pids-limit 512 "$image" /bin/bash -lc 'sleep 28800')
trap 'docker rm -f "$id" >/dev/null' EXIT
docker cp "$seed/." "$id:/seed/"
docker cp "$seed/distfiles/." "$id:/var/cache/distfiles/"
docker start "$id" >/dev/null
status=0
docker exec "$id" /bin/bash -lc '
    set -e
    chmod -R a+rX /seed /var/cache/distfiles
    bash /seed/capture.sh "$1"
' bash "$cpv" || status=$?
docker cp "$id:/corpus/." "$out/"
if ((status)); then exit "$status"; fi
python3 "$(dirname "$0")/candidates.py" "$out"
