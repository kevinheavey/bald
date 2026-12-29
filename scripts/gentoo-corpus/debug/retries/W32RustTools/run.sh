#!/bin/bash
# Run from the scratch directory populated by retry.py fetch.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cpv=$1
out=$2
python3 -B "$here/retry.py" verify . --cpv "$cpv"
grep -Fxq -- "$cpv" "plans/$cpv/packages"
mkdir "$out"
image=$(docker import base.tar)
id=
cleanup() {
    if [[ -n $id ]]; then docker rm -f "$id" >/dev/null; fi
    docker image rm "$image" >/dev/null
}
trap cleanup EXIT
id=$(docker create --network none --pull never --pids-limit 512 --hostname corpus "$image" /bin/bash -lc 'sleep 28800')
docker cp seed "$id:/seed"
docker cp "plans/$cpv/." "$id:/seed/"
docker start "$id" >/dev/null
docker exec "$id" /bin/bash -lc 'chmod -R a+rX /seed; bash /seed/setup.sh' 2>&1 | tee "$out/setup.log"
status=0
docker exec "$id" /bin/bash -lc 'bash /seed/capture.sh "$1"' bash "$cpv" 2>&1 |
    tee "$out/build.log" || status=$?
docker cp "$id:/corpus/." "$out/"
cp "plans/$cpv/plan.json" "$out/"
if ((status)); then exit "$status"; fi
python3 -B "$here/retry.py" report "$out"
