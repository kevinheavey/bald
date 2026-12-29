#!/bin/bash
# Use a private, verified cache and a new output directory outside Git.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
if [[ ${1:-} == --menu-patch ]]; then
    if (( $# != 1 )); then echo "--menu-patch selects only guile-ncurses" >&2; exit 2; fi
    set -- dev-scheme/guile-ncurses-3.1-r100
    menu_patch=yes
else
    menu_patch=no
fi
python3 -B "$here/retry.py" "$cache" "$@" --stage "$out"
cd "$out"
export DOCKER_CONFIG="$out/empty-config"
mkdir "$DOCKER_CONFIG"
image=$(python3 filter.py "$cache/base.tar" | docker import -)
id=
cleanup() {
    if [[ -n $id ]]; then docker rm -f "$id" >/dev/null; fi
    docker image rm "$image" >/dev/null
}
trap cleanup EXIT
failed=0
for seed in dev-scheme__*; do
    cpv=$(cat "$seed/packages")
    echo "Building $cpv"
    id=$(docker create --network none --hostname corpus --pids-limit 512 "$image" /bin/bash -lc 'sleep 7200')
    docker start "$id" >/dev/null
    docker exec "$id" mkdir -p /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp "$seed" "$id:/seed"
    docker cp "$here/guest.sh" "$id:/seed/guest.sh"
    if [[ $menu_patch == yes ]]; then
        docker cp "$here/menu.patch" "$id:/seed/menu.patch"
    fi
    dest="recaptured/$seed"
    mkdir -p "$dest"
    if docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1; then
        docker cp "$id:/corpus/." "$dest/"
        python3 -B "$here/evidence.py" "$cpv" "$dest" || failed=1
    else
        failed=1
        tail -30 "$dest/build.log" >&2
    fi
    docker rm -f "$id" >/dev/null
    id=
done
exit "$failed"
