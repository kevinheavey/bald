#!/usr/bin/env bash
# One networkless guest per CPV and a clean verifier with the same filtered base.
set -euo pipefail
umask 077
unset HF_TOKEN
here=$(cd "$(dirname "$0")" && pwd)
usage() {
    echo "usage: bash run.sh [--check captures | --baseline] cache-root new-output [exact-cpv ...]" >&2
    exit 2
}
captures=
mode=()
if [[ ${1:-} == --baseline ]]; then
    mode=(--baseline)
    shift
elif [[ ${1:-} == --check ]]; then
    (( $# >= 4 )) || usage
    captures=$(realpath "$2")
    shift 2
fi
(( $# >= 2 )) || usage
work=$(realpath "$1")
out=$(realpath -m "$2")
shift 2
python3 -B "$here/stage.py" "$work" "$@" --stage "$out" "${mode[@]}"
cd "$out"
mkdir docker-config audit
docker_local() {
    env -i PATH="$PATH" HOME="$out/docker-config" DOCKER_CONFIG="$out/docker-config" \
        docker --host=unix:///var/run/docker.sock "$@"
}
id=
image=
cleanup() {
    if [[ -n $id ]]; then docker_local rm -f "$id" >/dev/null; fi
    if [[ -n $image ]]; then docker_local image rm "$image" >/dev/null; fi
}
trap cleanup EXIT

create_guest() {
    local job=$1
    shift
    id=$(docker_local create --pull=never --network=none --hostname=corpus --pids-limit=512 \
        --security-opt=no-new-privileges "$image" "$@")
    docker_local inspect "$id" | python3 -I -c '
import json, sys
guest, = json.load(sys.stdin)
env = guest["Config"]["Env"] or []
host = guest["HostConfig"]
if (host["NetworkMode"] != "none" or guest["Mounts"] or host["Binds"] or host["Privileged"]
        or "no-new-privileges" not in host["SecurityOpt"]
        or any(not x.startswith("PATH=") for x in env)):
    raise SystemExit("unexpected network, mounts, privileges or environment")
print(json.dumps(dict(job=sys.argv[1], network=host["NetworkMode"], mounts=len(guest["Mounts"]),
                      privileged=host["Privileged"], security=host["SecurityOpt"],
                      environment=[x.partition("=")[0] for x in env])))
' "$job" >>isolation.jsonl
}

start_guest() {
    docker_local start -a "$id" && [[ $(docker_local wait "$id") == 0 ]]
}

image=$(python3 -I filter.py "$work/cache/base.tar" | docker_local import -)
failed=0
targets=()
if [[ -z $captures ]]; then mkdir recaptured; fi
for seed in media-sound__*; do
    cpv=$(cat "$seed/packages")
    if [[ -z $captures ]]; then
        echo "Building $cpv"
        create_guest "$cpv" /bin/bash -lc 'bash /seed/guest.sh'
        docker_local cp tree "$id:/tree"
        docker_local cp "$seed" "$id:/seed"
        docker_local cp "$here/guest.sh" "$id:/seed/guest.sh"
        if ! start_guest >"$seed/build.log" 2>&1; then
            echo "Failed $cpv, see $out/$seed/build.log" >&2
            failed=1
        else
            targets+=("$cpv")
        fi
        docker_local cp "$id:/corpus" "recaptured/$seed" || failed=1
        docker_local rm "$id" >/dev/null
        id=
    else
        [[ -d $captures/$seed && ! -L $captures/$seed ]] || exit 1
        targets+=("$cpv")
    fi
done

if (( ${#targets[@]} )); then
    cp "$here"/{stage,verify,compare}.py "$here/../../check_capture.py" \
        "$here/../../../"{replay,ld-capture}.py "$work/plan.json" audit/
    mkdir audit/captures
    create_guest verifier /usr/bin/python3 -I /audit/compare.py "${targets[@]}"
    docker_local cp audit "$id:/audit"
    for cpv in "${targets[@]}"; do
        seed=${cpv/\//__}
        docker_local cp "${captures:-recaptured}/$seed" "$id:/audit/captures/$seed"
    done
    start_guest >compare.log 2>&1 || failed=1
    docker_local cp "$id:/reports" reports || failed=1
    cat compare.log
fi
exit "$failed"
