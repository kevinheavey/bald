#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
python3 -B "$here/seed.py" "$cache" --stage "$out"
cd "$out"
export DOCKER_CONFIG="$out/docker-config"
mkdir -m700 "$DOCKER_CONFIG"
image=$(python3 filter.py "$cache/base.tar" | docker import -)
id=
cleanup() {
    if [[ -n $id ]]; then docker rm -f "$id" >/dev/null; fi
    docker image rm "$image" >/dev/null
}
trap cleanup EXIT
failed=0
for pkg in *__*; do
    echo "Building $pkg"
    id=$(docker create --network none --pull never --hostname corpus --pids-limit 512 "$image" /bin/bash -lc 'sleep 3600')
    docker start "$id" >/dev/null
    docker exec "$id" mkdir -p /opt /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp go.tgz "$id:/go.tgz"
    docker cp "$pkg/build" "$id:/seed"
    for script in guest.sh go.sh cc.sh; do
        docker cp "$here/$script" "$id:/seed/$script"
    done
    if ! docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$pkg/build.log" 2>&1; then
        tail -30 "$pkg/build.log" >&2
        failed=1
    fi
    docker cp "$id:/corpus" "$pkg/corpus" || failed=1
    docker rm -f "$id" >/dev/null
    id=
    python3 -B "$here/verify.py" "$pkg" || failed=1
done
exit "$failed"
