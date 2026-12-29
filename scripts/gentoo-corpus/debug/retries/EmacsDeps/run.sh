#!/usr/bin/env bash
# Run once per cache, or select exact CPVs for a smaller retry.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 "$here/stage.py" "$cache" --stage "$out"
cd "$out"
if (($# == 0)); then mapfile -t targets <seed/packages; else targets=("$@"); fi
for cpv in "${targets[@]}"; do grep -Fxq -- "$cpv" seed/packages || exit 2; done
base=$(python3 filter.py "$cache/base.tar" | docker import -)
id=
prepared=
cleanup() {
    if [[ -n $id ]]; then docker rm -f "$id" >/dev/null; fi
    if [[ -n $prepared ]]; then docker image rm "$prepared" >/dev/null; fi
    docker image rm "$base" >/dev/null
}
trap cleanup EXIT
start() {
    id=$(docker run -d --network none --hostname corpus --pids-limit 512 "$1" /bin/bash -lc 'sleep 7200')
}
capture() {
    local cpv=$1 dest=results/$1
    echo "Capturing $cpv"
    mkdir -p "$dest"
    if [[ -z $id ]]; then start "$prepared"; fi
    if ! docker exec "$id" bash -lc 'bash /seed/target.sh "$1"' bash "$cpv" >"$dest/build.log" 2>&1; then
        tail -30 "$dest/build.log" >&2
        failed=1
    else
        docker cp "$id:/corpus/." "$dest/"
        python3 -B "$here/verify.py" "$cpv" "$dest" || failed=1
    fi
    docker rm -f "$id" >/dev/null
    id=
}
failed=0
for mode in default dynamic; do
    group=()
    for cpv in "${targets[@]}"; do
        variant=default
        if [[ $cpv == app-emacs/vterm-* ]]; then variant=dynamic; fi
        if [[ $variant == "$mode" ]]; then group+=("$cpv"); fi
    done
    if ((${#group[@]} == 0)); then continue; fi
    start "$base"
    docker exec "$id" mkdir -p /var/db/repos/gentoo
    docker cp tree/. "$id:/var/db/repos/gentoo/"
    docker cp seed "$id:/seed"
    docker exec "$id" bash -lc 'bash /seed/bootstrap.sh "$1"' bash "$mode" >"$mode.log" 2>&1
    if ((${#group[@]} == 1)); then
        capture "${group[0]}"
        continue
    fi
    prepared=$(docker commit "$id")
    docker rm -f "$id" >/dev/null
    id=
    for cpv in "${group[@]}"; do capture "$cpv"; done
    docker image rm "$prepared" >/dev/null
    prepared=
done
exit "$failed"
