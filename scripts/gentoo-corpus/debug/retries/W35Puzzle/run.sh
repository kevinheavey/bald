#!/usr/bin/env bash
# Offline only. Always use a fresh base for verification and for each build.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
usage() {
    echo "Usage: bash $0 [--replay CAPTURES] CACHE NEW_OUTPUT [CPV ...]" >&2
    exit 2
}
captures=
if [[ ${1:-} == --replay ]]; then
    (( $# >= 4 )) || usage
    captures=$(realpath -e "$2")
    shift 2
fi
(( $# >= 2 )) || usage
cache=$(realpath -e "$1")
out=$(realpath -m "$2")
[[ ! -e $out ]] || { echo "Output already exists: $out" >&2; exit 2; }
shift 2
python3 -B "$here/stage.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config logs evidence

puzzle_docker() {
    env -i PATH="$PATH" HOME="$out/docker-config" docker --host=unix:///var/run/docker.sock \
        --config "$out/docker-config" "$@"
}

image=
id=
discard() {
    if [[ -n $id ]]; then
        puzzle_docker rm -f "$id" >/dev/null
        id=
    fi
}
cleanup() {
    discard
    if [[ -n $image ]]; then puzzle_docker image rm "$image" >/dev/null; fi
}
trap cleanup EXIT
trap 'exit 130' INT TERM HUP
image=$(python3 -IB filter.py "$cache/base.tar" | puzzle_docker import -)

start() {
    local isolation
    id=$(puzzle_docker create --pull=never --network=none --hostname corpus --pids-limit=512 \
        --security-opt=no-new-privileges --memory=6g "$image" /bin/bash -lc 'sleep 7200')
    isolation=$(puzzle_docker inspect --format \
        '{{.HostConfig.NetworkMode}} {{len .Mounts}} {{.HostConfig.Privileged}}' "$id")
    printf '%s %s\n' "$1" "$isolation" >>logs/isolation.log
    [[ $isolation == 'none 0 false' ]]
    puzzle_docker start "$id" >/dev/null
}

seed_guest() {
    start "$1"
    puzzle_docker exec "$id" mkdir -p /var/db/repos/gentoo /var/cache/binpkgs
    puzzle_docker cp tree/. "$id:/var/db/repos/gentoo/"
    puzzle_docker cp "$1" "$id:/seed"
    puzzle_docker cp "$here/guest.sh" "$id:/seed/guest.sh"
}

failed=0
if [[ -z $captures ]]; then
    mkdir recaptured
    if [[ -d bootstrap ]]; then
        echo "Building Cython and lxml for itstool"
        seed_guest bootstrap
        if puzzle_docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >logs/bootstrap.log 2>&1; then
            puzzle_docker cp "$id:/var/cache/binpkgs/dev-python" dev-python
        else
            echo "Building helpers failed, see $out/logs/bootstrap.log" >&2
            failed=1
        fi
        discard
    fi
fi

for seed in seeds/*; do
    slug=${seed#seeds/}
    cpv=$(cat "$seed/packages")
    if [[ -z $captures ]]; then
        if [[ -d bootstrap && ! -d dev-python && $cpv != games-puzzle/gweled-0.9.1-r3 ]]; then
            echo "$cpv blocked by missing itstool helpers" >&2
            continue
        fi
        echo "Building $cpv"
        seed_guest "$seed"
        if [[ $cpv != games-puzzle/gweled-0.9.1-r3 ]]; then
            puzzle_docker cp dev-python "$id:/var/cache/binpkgs/dev-python"
        fi
        if ! puzzle_docker exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"logs/$slug.log" 2>&1; then
            echo "$cpv failed, see $out/logs/$slug.log" >&2
            puzzle_docker cp "$id:/corpus" "recaptured/$slug" || true
            discard
            failed=1
            continue
        fi
        puzzle_docker cp "$id:/corpus" "recaptured/$slug"
        discard
    fi

    echo "Checking $cpv and replaying with GNU ld.bfd"
    start "verify/$slug"
    puzzle_docker cp "${captures:-recaptured}/$slug" "$id:/capture"
    puzzle_docker cp "$seed/retry.json" "$id:/plan.json"
    puzzle_docker cp "$here/../../../replay.py" "$id:/replay.py"
    puzzle_docker cp "$here/../../check_capture.py" "$id:/check_capture.py"
    puzzle_docker cp "$here/verify.py" "$id:/verify.py"
    if puzzle_docker exec "$id" /bin/bash -lc 'python3 -IB /verify.py' >"logs/$slug.report"; then
        mv "logs/$slug.report" "evidence/$slug.json"
    else
        echo "$cpv verification failed" >&2
        failed=1
    fi
    discard
done
exit "$failed"
