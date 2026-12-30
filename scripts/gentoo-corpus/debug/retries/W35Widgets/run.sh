#!/usr/bin/env bash
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
if (( $# < 2 )) || [[ $1 == --replay && $# -lt 4 ]]; then
    echo "usage: bash run.sh [--replay RECAPTURED] CACHE NEW_OUT [CPV ...]" >&2
    exit 2
fi
raw=
if [[ ${1:-} == --replay ]]; then
    raw=$(realpath "$2")
    shift 2
fi
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/retry.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config evidence
if [[ -z $raw ]]; then mkdir recaptured; fi
unset DOCKER_HOST DOCKER_CONTEXT DOCKER_TLS DOCKER_TLS_VERIFY DOCKER_CERT_PATH
export DOCKER_CONFIG="$out/docker-config"
engine() { docker --host=unix:///var/run/docker.sock "$@"; }
image=$(python3 -I "$cache/filter.py" "$cache/base.tar" | engine import -)
trap 'engine image rm "$image" >/dev/null' EXIT

new_guest() {
    id=$(engine create --network none --hostname corpus --pids-limit 512 --memory 8g \
        --security-opt no-new-privileges "$image" /bin/bash -c 'sleep 7200')
    trap 'engine rm -f "$id" >/dev/null' EXIT
    [[ $(engine inspect -f '{{.HostConfig.NetworkMode}} {{len .Mounts}} {{if .Config.Env}}env{{else}}clean{{end}}' "$id") == 'none 0 clean' ]]
    engine start "$id" >/dev/null
}

capture() (
    set -e
    mkdir "$dest"
    new_guest
    engine exec "$id" mkdir -p /var/db/repos/gentoo
    engine cp tree/. "$id:/var/db/repos/gentoo/"
    engine cp "$seed" "$id:/seed"
    engine cp "$here/guest.sh" "$id:/seed/"
    status=0
    engine exec "$id" /bin/bash -lc 'bash /seed/guest.sh' >"$dest/build.log" 2>&1 || status=$?
    if (( status )); then tail -35 "$dest/build.log" >&2; fi
    if engine exec "$id" test -d /corpus; then engine cp "$id:/corpus/." "$dest/"; fi
    exit "$status"
)

replay() (
    set -e
    new_guest
    engine exec "$id" mkdir /seed /capture
    for path in "$here/verify.py" "$here/../../check_capture.py" "$here/../../../replay.py" "$seed/plan.json"; do
        engine cp "$path" "$id:/seed/"
    done
    engine cp "$dest/." "$id:/capture/"
    if ! engine exec "$id" /usr/bin/python3 -B /seed/verify.py \
            >"evidence/$seed.tmp" 2>"evidence/$seed.log"; then
        cat "evidence/$seed.log" >&2
        exit 1
    fi
    mv "evidence/$seed.tmp" "evidence/$seed.json"
    echo "Verified $seed"
)

# Keep independent failures visible. Each function enables errexit in its own subshell.
failed=0
set +e
for seed in dev-libs__*; do
    dest="${raw:-recaptured}/$seed"
    if [[ -z $raw ]]; then
        echo "Capturing $seed"
        capture
        if (( $? )); then failed=1; continue; fi
    fi
    echo "Replaying $seed"
    replay
    if (( $? )); then failed=1; fi
done
exit "$failed"
