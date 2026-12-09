#!/usr/bin/env bash
# Fetch packages still on the runner's nearby Ubuntu mirror. The pinned apt
# indexes choose every version and supply its SHA-256. Leave cache misses to
# apt-get install, which can fetch older packages from the snapshot.
set -euo pipefail

apt-get -qq --print-uris -o Acquire::ForceHash=SHA256 install "$@" |
    awk '/^\x27/ && $4 ~ /^SHA256:/ { print }' |
    xargs -r -n4 -P8 bash -c '
        uri=$1
        name=$2
        hash=$4
        [[ "$uri" == */pool/* ]] || exit 0
        archives="$RUNNER_TEMP/apt-archives"
        mirror="http://azure.archive.ubuntu.com/ubuntu/pool/${uri#*/pool/}"
        if /usr/lib/apt/apt-helper -o Acquire::Retries=0 -o Acquire::http::Timeout=10 \
            download-file "$mirror" "$archives/partial/$name" "$hash" >/dev/null 2>&1; then
            mv -- "$archives/partial/$name" "$archives/$name" || exit 1
            echo "$name"
        fi
    ' prefetch | awk 'END { print "Prefetched " NR + 0 " packages from the Ubuntu mirror" }'
