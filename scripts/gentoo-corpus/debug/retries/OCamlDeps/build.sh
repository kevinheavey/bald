#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
image=$1
seed=$2
dest=results/$seed
mkdir -p results
mkdir "$dest"
id=$(docker create --pull=never --network none --hostname corpus --pids-limit 512 --security-opt=no-new-privileges "$image" /bin/bash -lc 'sleep 7200')
trap 'docker rm -f "$id" >/dev/null' EXIT
docker start "$id" >/dev/null
docker exec "$id" mkdir -p /var/db/repos/gentoo
docker cp tree/. "$id:/var/db/repos/gentoo/"
docker cp "$seed" "$id:/seed"
docker cp "$here/guest.sh" "$id:/seed/guest.sh"
docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1
docker cp "$id:/corpus/." - >"$dest/raw.tar"
echo "$seed compiled"
