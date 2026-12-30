#!/usr/bin/env bash
# One new offline container per attempt. The caller has verified the image and seed.
set -euo pipefail
image=$1 tree=$2 seed=$3 out=$4 cpv=$5
mkdir "$out"
id=$(docker create --network none --hostname corpus --pids-limit 512 "$image" /bin/bash -lc 'sleep 28800')
trap 'docker rm -f "$id" >/dev/null' EXIT
[[ $(docker inspect --format '{{.HostConfig.NetworkMode}} {{len .Mounts}}' "$id") == 'none 0' ]]
docker start "$id" >/dev/null
docker exec "$id" mkdir -p /var/db/repos/gentoo
docker cp "$tree/." "$id:/var/db/repos/gentoo/"
docker cp "$seed" "$id:/seed"
docker exec "$id" bash -ec 'chmod -R a+rX /var/db/repos/gentoo /seed; bash /seed/configure.sh'
status=0
docker exec "$id" /bin/bash -lc 'bash /seed/capture.sh "$1"' bash "$cpv" || status=$?
docker cp "$id:/corpus/." "$out/"
exit "$status"
