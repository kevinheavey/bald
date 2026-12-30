#!/usr/bin/env bash
# Stage from a private cache, then build and relink in separate disposable guests.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/recipe.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir empty-config

# Suppress Docker registry settings, proxy injection and remote contexts.
local_docker() {
    env -i PATH="$PATH" HOME="$out/empty-config" docker --config "$out/empty-config" \
        --host=unix:///var/run/docker.sock "$@"
}

image=
id=
create_guest() {
    id=$(local_docker create --pull=never --network=none --hostname=corpus \
        --security-opt=no-new-privileges --pids-limit=512 "$image" /bin/bash -lc "$1")
    local state
    state=$(local_docker inspect -f '{{.HostConfig.NetworkMode}} {{len .Mounts}} {{len .Config.Env}}' "$id")
    [[ $state == 'none 0 0' ]] || { echo 'Unexpected Docker configuration' >&2; exit 1; }
}

remove_guest() {
    local_docker rm -f "$id" >/dev/null
    id=
}

cleanup() {
    if [[ -n $id ]]; then remove_guest; fi
    if [[ -n $image ]]; then local_docker image rm "$image" >/dev/null; fi
}
trap cleanup EXIT
image=$(python3 -I filter.py "$cache/base.tar" | local_docker import -)
failed=0
for seed in media-gfx__*; do
    dest="recaptured/$seed"
    mkdir -p "$dest"
    echo "Building $seed"
    create_guest 'bash /guest.sh'
    local_docker cp tree "$id:/qt-tree"
    local_docker cp "$seed" "$id:/seed"
    local_docker cp "$here/guest.sh" "$id:/guest.sh"
    status=0
    local_docker start -a "$id" >"$dest/build.log" 2>&1 || status=$?
    local_docker cp "$id:/corpus/." "$dest/" || status=1
    remove_guest
    if ((status)); then
        tail -30 "$dest/build.log" >&2
        failed=1
        continue
    fi
    if ! python3 -B "$here/verify.py" "$seed/retry.json" "$dest"; then
        failed=1
        continue
    fi

    # The replay guest never receives the build tree or the application.
    create_guest 'python3 -B /relink.py'
    local_docker cp "$dest/qt-images.json" "$id:/evidence.json"
    local_docker cp "$dest/records/links-bfd" "$id:/links"
    local_docker cp "$dest/store" "$id:/store"
    local_docker cp "$here/../../../replay.py" "$id:/replay.py"
    local_docker cp "$here/../../check_capture.py" "$id:/check_capture.py"
    local_docker cp "$here/relink.py" "$id:/relink.py"
    if local_docker start -a "$id" >"$dest/relink.tmp" 2>"$dest/relink.log" &&
            [[ -s $dest/relink.tmp ]]; then
        mv "$dest/relink.tmp" "$dest/relink.json"
        cat "$dest/relink.json"
    else
        tail -30 "$dest/relink.log" >&2
        failed=1
    fi
    remove_guest
done
exit "$failed"
