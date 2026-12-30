#!/bin/bash
# Run from a fresh verified shard directory with rootless Docker.
set -euo pipefail
test "$(docker info --format '{{.Driver}}')" = vfs
docker info --format '{{json .SecurityOptions}}' | grep -q rootless
echo '856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843  base.tar' | sha256sum -c -
image=$(python build/filter.py base.tar | docker import -)
id=$(docker create --network none --hostname build --pids-limit 512 "$image" /bin/bash -lc 'sleep 86400')
docker start "$id"
trap 'docker stop -t 1 "$id"' EXIT
docker exec "$id" mkdir -p /var/db/repos/gentoo
docker cp tree/. "$id:/var/db/repos/gentoo/"
docker cp build "$id:/seed"
docker exec "$id" /bin/bash -lc 'set -e; chmod -R a+rX /var/db/repos/gentoo; bash /seed/deps.sh; bash /seed/configure.sh'
while read -r cpv; do
    dest="recaptured/${cpv//\//__}"
    mkdir -p "$dest"
    docker exec "$id" /bin/bash -lc 'export HCFLAGS="-O0 -g"; bash /seed/capture.sh "$1"' bash "$cpv"
    docker cp "$id:/corpus/." "$dest/"
done < build/packages
