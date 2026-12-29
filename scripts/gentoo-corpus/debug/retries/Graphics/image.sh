#!/bin/bash
# Run in the trusted input directory before any builds.
set -euo pipefail
sha256sum -c <<'SUMS'
a7a45c78c6961a6fd90fae0e8f034ba3a60c0baaafbdd5ddaf88cd9af6ab6ce0  tree.tgz
856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843  base.tar
b1dbc26c24ffd8f6348fe1bb7ec96617b81b3ed56944912fda7e050a1970d92f  build/filter.py
SUMS
mkdir tree
tar xzf tree.tgz --strip-components=1 -C tree
python3 build/filter.py base.tar | docker import - > base.id
id=$(docker create --network none "$(cat base.id)" /bin/bash -c 'mkdir -p /var/db/repos/gentoo')
trap 'docker rm -f "$id" >/dev/null' EXIT
docker start -a "$id"
docker cp tree/. "$id:/var/db/repos/gentoo/"
docker commit "$id" > image.id
