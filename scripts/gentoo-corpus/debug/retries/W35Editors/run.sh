#!/usr/bin/env bash
# Usage: bash run.sh CACHE NEW-OUTPUT [exact-cpv ...]
# Or:    bash run.sh --replay CAPTURES CACHE NEW-OUTPUT [exact-cpv ...]
set -euo pipefail
umask 077
if (( $# < 2 )) || [[ $1 == --replay && $# -lt 4 ]]; then
    echo "Usage: bash run.sh [--replay CAPTURES] CACHE NEW-OUTPUT [exact-cpv ...]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
captures=
if [[ ${1:-} == --replay ]]; then captures=$(realpath -e "$2"); shift 2; fi
cache=$(realpath -e "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/prepare.py" "$cache" --stage "$out"
cd "$out"
if (( ! $# )); then mapfile -t targets < targets; set -- "${targets[@]}"; fi
for cpv in "$@"; do
    [[ $cpv != *$'\n'* ]] && grep -Fxq -- "$cpv" targets || { echo "Unknown CPV" >&2; exit 2; }
done
[[ $(printf '%s\n' "$@" | sort -u | wc -l) == "$#" ]] || exit 2

mkdir client verify
cp "$here/verify.py" "$here/../../check_capture.py" "$here/../../../replay.py" verify/
cp "$here/common.sh" "$here/binaries.sh" seed/
# Do not pass client credentials, proxy settings or a remote Docker context.
local_docker() {
    env -i PATH="$PATH" docker --config "$out/client" --host unix:///var/run/docker.sock "$@"
}
id= image= prepared=
remove_guest() {
    if [[ -n $id ]]; then local_docker rm -f "$id" >/dev/null; id=; fi
}
cleanup() {
    remove_guest
    if [[ -n $prepared ]]; then local_docker image rm --no-prune "$prepared" >/dev/null; fi
    if [[ -n $image ]]; then local_docker image rm "$image" >/dev/null; fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
guest() {
    id=$(local_docker create --network none --hostname corpus --pids-limit 512 \
        --security-opt no-new-privileges --pull never "$1" /bin/sleep 14400)
    [[ $(local_docker inspect --format '{{.HostConfig.NetworkMode}} {{len .Mounts}} {{len .Config.Env}}' "$id") == "none 0 0" ]]
    local_docker start "$id" >/dev/null
}

image=$(python3 -B "$here/filter_base.py" "$cache/base.tar" | local_docker import -)
if [[ -z $captures ]]; then
    guest "$image"
    local_docker cp seed "$id:/seed"
    echo "Preparing shared dependencies"
    local_docker exec "$id" /bin/bash -lc 'bash /seed/common.sh' >prepare.log 2>&1 ||
        { tail -60 prepare.log >&2; exit 1; }
    prepared=$(local_docker commit "$id")
    remove_guest
fi

failed=0
for cpv in "$@"; do
    name=${cpv//\//__}
    dest="results/$name"
    mkdir -p "$dest"
    cp "$name/plan.json" "$dest/"
    if [[ -z $captures ]]; then
        echo "Capturing $cpv"
        guest "$prepared"
        local_docker cp "$name" "$id:/job"
        local_docker cp "$here/job.sh" "$id:/job/job.sh"
        ok=1
        local_docker exec "$id" /bin/bash -lc 'bash /job/job.sh' >"$dest/build.log" 2>&1 || ok=0
        local_docker cp "$id:/corpus" "$dest/corpus" || ok=0
        remove_guest
        if (( ! ok )); then tail -50 "$dest/build.log" >&2; failed=1; continue; fi
        corpus=$dest/corpus
    else
        corpus=$captures/$name/corpus
    fi
    echo "Checking and replaying $cpv"
    guest "$image"
    local_docker cp verify "$id:/verify"
    local_docker cp "$name/plan.json" "$id:/verify/plan.json"
    local_docker cp "$corpus" "$id:/capture"
    if ! local_docker exec "$id" /usr/bin/python3 -B /verify/verify.py \
            >"$dest/evidence.json" 2>"$dest/verify.log"; then
        failed=1
    fi
    cat "$dest/verify.log" >&2
    remove_guest
done
exit "$failed"
