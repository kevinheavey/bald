#!/usr/bin/env bash
# run.sh [--replay PREVIOUS_RUN] CACHE NEW_RUN [EXACT_CPV ...]
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
usage() {
    echo "Usage: bash run.sh [--replay PREVIOUS_RUN] CACHE NEW_RUN [EXACT_CPV ...]" >&2
    exit "$1"
}
[[ ${1-} != --help ]] || usage 0
(($# >= 2)) || usage 2
previous=
if [[ ${1-} == --replay ]]; then
    (($# >= 4)) || usage 2
    previous=$(realpath -e "$2")
    shift 2
fi
cache=$(realpath -e "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/retry.py" "$cache" --stage "$out"
cd "$out"
if (($# == 0)); then
    mapfile -t targets < seed/packages
else
    targets=("$@")
    for cpv in "$@"; do
        [[ $cpv =~ ^x11-plugins/[a-z0-9.-]+$ ]] && grep -Fxq -- "$cpv" seed/packages || {
            echo "Invalid CPV: $cpv" >&2
            exit 2
        }
    done
    [[ $(printf '%s\n' "$@" | sort -u | wc -l) == "$#" ]] || exit 2
fi

# Only a local daemon. No inherited registry credentials or Docker proxy injection.
unset DOCKER_CONTEXT DOCKER_TLS DOCKER_TLS_VERIFY DOCKER_CERT_PATH
export DOCKER_CONFIG="$out/docker-config" DOCKER_HOST=unix:///var/run/docker.sock
mkdir "$DOCKER_CONFIG" verify recaptured
cp "$here"/../../check_capture.py "$here"/../../../replay.py "$here"/verify.py seed/inputs.json verify/
base= prepared= builder= verifier=
cleanup() {
    local id rc=$?
    for id in "$builder" "$verifier"; do
        if [[ -n $id ]]; then docker rm -f "$id" >/dev/null || rc=1; fi
    done
    for id in "$prepared" "$base"; do
        if [[ -n $id ]]; then docker image rm --no-prune "$id" >/dev/null || rc=1; fi
    done
    exit "$rc"
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

create_guest() {
    docker create --pull=never --network=none --hostname=corpus --pids-limit=512 \
        --memory=6g --security-opt=no-new-privileges "$1" /bin/bash -lc 'sleep 7200'
}

start_guest() {
    local fmt='{{.HostConfig.NetworkMode}} {{len .Mounts}} {{.HostConfig.Privileged}} {{len .Config.Env}}'
    [[ $(docker inspect --format "$fmt" "$1") == "none 0 false 0" ]]
    docker start "$1" >/dev/null
}

base=$(python3 -I "$cache/filter.py" "$cache/base.tar" | docker import -)
if [[ -z $previous ]]; then
    echo "Preparing the common dependency image (prepare.log)"
    builder=$(create_guest "$base")
    docker cp seed "$builder:/seed"
    start_guest "$builder"
    docker exec "$builder" /bin/bash -lc 'bash /seed/prepare.sh' >prepare.log 2>&1
    prepared=$(docker commit "$builder")
    docker rm -f "$builder" >/dev/null
    builder=
fi

verifier=$(create_guest "$base")
docker cp verify "$verifier:/verify"
docker cp seed/binpkgs "$verifier:/verify/binpkgs"
start_guest "$verifier"
failed=0
for cpv in "${targets[@]}"; do
    name=${cpv//\//__}
    dest=recaptured/$name
    mkdir "$dest"
    if [[ -z $previous ]]; then
        echo "Compiling $cpv"
        builder=$(create_guest "$prepared")
        start_guest "$builder"
        rc=0
        docker exec "$builder" /bin/bash -lc 'bash /seed/target.sh "$1"' bash "$cpv" \
            >"$dest/build.log" 2>&1 || rc=$?
        docker cp "$builder:/corpus/." - >"$dest/corpus.tar" || rc=1
        docker rm -f "$builder" >/dev/null
        builder=
        if ((rc)); then
            echo "Failed $cpv (see $out/$dest/build.log)" >&2
            failed=1
            continue
        fi
        corpus="$dest/corpus.tar"
    else
        corpus="$previous/$dest/corpus.tar"
    fi
    # Keep the untrusted archive opaque on the host. Restore in the clean
    # guest, outside the separate empty chroot used for each link.
    if docker exec -i "$verifier" /bin/bash -lc 'LC_ALL=C python3 -I /verify/verify.py "$1"' \
        bash "$cpv" <"$corpus" >"$dest/evidence.json" 2>"$dest/verify.log"; then
        echo "Verified $cpv (identical)"
    else
        echo "Rejected $cpv (see $out/$dest/verify.log)" >&2
        failed=1
    fi
done
exit "$failed"
