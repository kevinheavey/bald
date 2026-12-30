#!/usr/bin/env bash
# All downloads are separate from this offline runner.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/stage.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config recaptured

# Do not inherit Docker contexts, credentials, proxy settings or remote daemons.
local_docker() {
    env -i PATH="$PATH" HOME="$out/docker-config" docker --config "$out/docker-config" \
        --host unix:///var/run/docker.sock "$@"
}
image=$(python3 -B filter.py "$cache/base.tar" | local_docker import -)
id=
remove_guest() {
    if [[ -n $id ]]; then
        local_docker rm -f "$id" >/dev/null
        id=
    fi
}
cleanup() {
    remove_guest
    local_docker image rm "$image" >/dev/null
}
trap cleanup EXIT

new_guest() {
    id=$(local_docker create --network none --pull never --hostname corpus --pids-limit 512 \
        "$image" /bin/bash -lc "$1")
    local info='{{.HostConfig.NetworkMode}} {{len .Mounts}} {{len .Config.Env}}'
    [[ $(local_docker inspect -f "$info" "$id") == 'none 0 0' ]]
}

start_guest() {
    local_docker start -a "$id" || return $?
    [[ $(local_docker inspect -f '{{.State.Status}} {{.State.ExitCode}}' "$id") == 'exited 0' ]]
}

failed=0
for seed in media-sound__*; do
    dest="recaptured/$seed"
    mkdir "$dest"
    echo "Building $(cat "$seed/packages")"
    new_guest 'bash /seed/guest.sh'
    local_docker cp tree "$id:/var/db/repos/gentoo"
    local_docker cp "$seed" "$id:/seed"
    # Keep host logs and verdicts outside the untrusted capture directory.
    status=0
    start_guest >"$seed/build.log" 2>&1 || status=$?
    local_docker cp "$id:/corpus/." "$dest/" || status=1
    remove_guest
    echo "$status" > "$seed/guest.status"
    if (( status )); then
        echo "$seed: guest failed ($status), see $seed/build.log" >&2
        failed=1
        continue
    fi
    if ! python3 -B "$here/verify.py" "$seed/retry.json" "$dest" >"$seed/evidence.json"; then
        echo "$seed: evidence failed" >&2
        failed=1
        continue
    fi

    # No build tree, target ELF or merged binary packages enter the replay guest.
    new_guest 'python3 -B /relink_guest.py'
    local_docker cp "$here/../../../replay.py" "$id:/replay.py"
    local_docker cp "$here/relink_guest.py" "$id:/relink_guest.py"
    local_docker cp "$dest/store" "$id:/store"
    local_docker cp "$dest/records/links-bfd" "$id:/links"
    local_docker cp "$seed/evidence.json" "$id:/evidence.json"
    if ! start_guest >"$seed/relink.sha256" 2>"$seed/relink.log"; then
        echo "$seed: relink failed, see $seed/relink.log" >&2
        failed=1
    else
        cat "$seed/relink.sha256"
    fi
    remove_guest
done
exit "$failed"
