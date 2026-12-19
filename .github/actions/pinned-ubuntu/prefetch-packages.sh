#!/usr/bin/env bash
# Fetch packages still on the runner's nearby Ubuntu mirror. The pinned apt
# indexes choose every version and supply its SHA-256. Leave cache misses to
# apt-get install, which can fetch older packages from the snapshot.
set -euo pipefail

# APT's socket timeout restarts on progress and redirects. Bound the
# entire speculative mirror pass, including retries across all packages.
# The worker shell expands the positional arguments passed by xargs.
# shellcheck disable=SC2016
apt-get -qq --print-uris -o Acquire::ForceHash=SHA256 install "$@" |
    awk '/^\x27/ && $4 ~ /^SHA256:/ { print }' |
    timeout --kill-after=5s 180s xargs -r -n4 -P16 bash -c '
        uri=$1
        name=$2
        hash=$4
        [[ "$uri" == */pool/* ]] || exit 0
        archives="$RUNNER_TEMP/apt-archives"
        # Launchpad also serves superseded builds that have left the live pool.
        pool="pool/${uri#*/pool/}"
        for url in "http://azure.archive.ubuntu.com/ubuntu/$pool" "https://mirrors.edge.kernel.org/ubuntu/$pool" \
            "https://launchpad.net/ubuntu/+archive/primary/+files/${uri##*/}"; do
            if /usr/lib/apt/apt-helper -o Acquire::Retries=0 -o Acquire::http::Timeout=10 \
                download-file "$url" "$archives/partial/$name.mirror" "$hash" >/dev/null 2>&1; then
                mv -- "$archives/partial/$name.mirror" "$archives/$name" || exit 1
                echo "$name"
                break
            fi
        done
    ' prefetch | awk 'END { print "Prefetched " NR + 0 " packages from the Ubuntu mirror" }' ||
    echo "::warning::Mirror prefetch incomplete. APT will fetch remaining packages from the pinned snapshot."
