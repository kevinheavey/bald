#!/bin/bash
# Download separately. Only the second mode installs files, inside Docker.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$1"
mkdir -p docker deb
base=debian@sha256:12c396bd585df7ec21d5679bb6a83d4878bc4415ce926c9e5ea6426d23c60bdc
export DOCKER_CONFIG="$PWD/docker"
if [[ $2 == fetch ]]; then
    docker pull "$base"
    awk '{print $2}' "$here/deps.lock" | xargs -P8 -n1 bash -ec '
        curl -qfsSL --retry 3 "https://deb.debian.org/debian/$1" -o "deb/${1##*/}"
    ' bash
elif [[ $2 != install ]]; then
    exit 2
fi
files=()
while read -r digest path; do
    file=${path##*/}
    echo "$digest  deb/$file" | sha256sum -c --quiet -
    files+=("$file")
done < "$here/deps.lock"
if [[ $2 == install ]]; then
    id=$(docker create -i --network none --pull never "$base" bash -ec '
        cd /tmp
        tar xf -
        DEBIAN_FRONTEND=noninteractive apt-get -y install /tmp/*.deb
        rm ./*.deb
    ')
    trap 'docker rm -f "$id" >/dev/null' EXIT
    tar -C deb -cf - "${files[@]}" | docker start -ai "$id" >prep.log 2>&1
    docker commit "$id" >image
fi
