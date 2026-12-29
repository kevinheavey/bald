#!/bin/bash
# Run one generated plan on a local dependency image, retaining failed logs too.
set -euo pipefail
image=${1:?local image ID}
plan=${2:?generated plan directory}
out=${3:?new output directory}
[[ $image =~ ^sha256:[a-f0-9]{64}$ && -f $plan/plan.json ]]
mkdir "$out"
id=$(docker create --pull never --network none --hostname corpus --pids-limit 512 \
    "$image" /bin/bash -lc 'bash /text/capture_text.sh')
trap 'docker rm -f "$id" >/dev/null' EXIT
docker cp "$plan" "$id:/text"
status=0
docker start -a "$id" >"$out/build.log" 2>&1 || status=$?
printf '%s\n' "$status" >"$out/exit"
if ((status != 0)); then
    tail -30 "$out/build.log" >&2
    exit "$status"
fi
docker cp "$id:/corpus/." "$out/corpus"
