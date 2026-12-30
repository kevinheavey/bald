#!/bin/bash
# From the shard directory, after build/prepare.py and unpacking the reference tar.
set -euo pipefail
echo '856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843  base.tar' | sha256sum -c -
image=$(python build/filter.py base.tar | docker import -)
id=$(docker create --network none --hostname corpus --pids-limit 512 "$image" /bin/bash -lc 'sleep 28800')
docker start "$id"
docker exec "$id" mkdir -p /var/db/repos/gentoo
docker cp tree/. "$id:/var/db/repos/gentoo/"
docker cp build "$id:/seed"
docker exec "$id" /bin/bash -lc 'chmod -R a+rX /var/db/repos/gentoo; bash /seed/configure.sh'
while read -r cpv; do
    [ -n "$cpv" ] || continue
    dest="recaptured/${cpv//\//__}"
    mkdir -p "$dest"
    docker exec "$id" /bin/bash -lc 'bash /seed/capture.sh "$1"' bash "$cpv"
    docker cp "$id:/corpus/." "$dest/"
done < build/packages
docker stop -t 1 "$id"
