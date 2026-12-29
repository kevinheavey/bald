#!/usr/bin/env bash
# Usage: bash run.sh CACHE NEW-OUTPUT [CATEGORY/PF ...]
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
cache=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/w33_glib.py" "$cache" "$@" --stage "$out"
cd "$out"
mkdir docker-config recaptured
# Use only the local daemon, with no registry credentials or proxy defaults.
local_docker() {
    env -i PATH="$PATH" HOME="$out/docker-config" docker --config "$out/docker-config" \
        --host=unix:///var/run/docker.sock "$@"
}
create_worker() {
    id=$(local_docker create --pull=never --network=none --hostname corpus --pids-limit 512 \
        --memory 6g --security-opt no-new-privileges "$image" /bin/bash -lc "$2")
    local_docker inspect --format '{{.HostConfig.NetworkMode}} {{len .Mounts}}' "$id" >"$1"
    grep -Fxq 'none 0' "$1"
}
image=
id=
cleanup() {
    if [[ -n $id ]]; then local_docker rm -f "$id" >/dev/null; fi
    if [[ -n $image ]]; then local_docker image rm "$image" >/dev/null; fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
image=$(python3 -I "$cache/filter.py" "$cache/base.tar" | local_docker import -)
failed=0
for seed in *__*; do
    cpv=$(cat "$seed/packages")
    dest=reports/$seed
    mkdir -p "$dest"
    echo "Building $cpv"
    create_worker "$dest/isolation" 'bash /seed/guest.sh'
    local_docker cp tree "$id:/tree"
    local_docker cp "$seed" "$id:/seed"
    if ! local_docker start -a "$id" >"$dest/build.log" 2>&1 ||
       [[ $(local_docker wait "$id") != 0 ]]; then
        echo "Build failed for $cpv, see $out/$dest/build.log" >&2
        failed=1
    elif local_docker cp "$id:/corpus" "recaptured/$seed" &&
         LC_ALL=C DEBUGINFOD_URLS= python3 -B "$here/verify.py" "recaptured/$seed" "$cpv" \
            >"$dest/evidence.tmp" 2>"$dest/verify.log"; then
        mv "$dest/evidence.tmp" "$dest/evidence.json"
        echo "Verified $cpv"
    else
        echo "Verification failed for $cpv, see $out/$dest" >&2
        failed=1
    fi
    local_docker rm -f "$id" >/dev/null
    id=
done
if ((failed)); then exit 1; fi

# Recreate only the checked link inputs, away from all build directories.
mkdir -p replay/evidence
cp "$here"/{relink_w33.py,../../check_capture.py,../../../replay.py} replay/
for dest in reports/*; do
    cp "$dest/evidence.json" "replay/evidence/${dest##*/}"
done
create_worker replay-isolation 'python3 -I /w33/relink_w33.py'
local_docker cp replay "$id:/w33"
local_docker cp recaptured "$id:/captures"
local_docker start -a "$id" >relinked.tmp
[[ $(local_docker wait "$id") == 0 ]]
mv relinked.tmp relinked.json
cat relinked.json
