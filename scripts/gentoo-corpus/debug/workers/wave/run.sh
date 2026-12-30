set -eo pipefail
unset HF_TOKEN
echo '856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843  base.tar' | sha256sum -c -
docker info --format '{{.Driver}} {{json .SecurityOptions}}' | grep -E '^vfs .*rootless'
python build/filter.py base.tar | docker import - > image
id=$(docker create --network none --hostname build --pids-limit 512 "$(cat image)" /bin/bash -lc 'sleep 14400')
echo "$id" > cid
trap 'docker stop -t 1 "$id"' EXIT
docker start "$id"
docker inspect --format '{{.HostConfig.NetworkMode}} {{json .Mounts}}' "$id"
docker exec "$id" mkdir -p /var/db/repos/gentoo
tar -C tree -cf - profiles eclass licenses metadata/layout.conf $(python -c 'import pyarrow.parquet as pq;print(*pq.read_table("packages.parquet")["cp"].to_pylist())') sys-libs/glibc sys-devel/gcc sys-devel/binutils sys-apps/portage sys-libs/ncurses sys-libs/readline | docker cp - "$id:/var/db/repos/gentoo/"
docker cp seed "$id:/seed"
docker exec "$id" /bin/bash -lc 'chmod -R a+rX /var/db/repos/gentoo; bash /seed/configure.sh'
bash build/batch.sh 1 6 18 20 23 19 10 9 21 3 7 11 29 26
set -eo pipefail
unset HF_TOKEN
id=$(cat cid)
python -c 'import json;print(*json.load(open("dependencies.json")),sep="\n")' > deps/list
cp build/install.sh deps/
docker cp deps "$id:/deps"
docker cp extra/. "$id:/var/cache/distfiles/"
tar -C tree -cf - x11-base/{xorg-proto,xcb-proto} x11-libs/{xtrans,xcb-util-keysyms} dev-libs/uthash kde-frameworks/extra-cmake-modules |docker cp - "$id:/var/db/repos/gentoo/"
docker exec "$id" /bin/bash -lc 'chmod -R a+rX /var/db/repos/gentoo /var/cache/distfiles; bash /deps/install.sh'
bash build/batch.sh 17 16 13 5 4 2 8 12 15 22
for d in x11-base/xorg-proto/xorg-proto-2025.1 x11-libs/xtrans/xtrans-1.6.0 x11-base/xcb-proto/xcb-proto-1.17.0 dev-libs/uthash/uthash-2.3.0-r1 kde-frameworks/extra-cmake-modules/extra-cmake-modules-6.31.0 x11-libs/xcb-util-keysyms/xcb-util-keysyms-0.4.1; do
 docker exec "$id" /bin/bash -lc 'timeout 180 ebuild /var/db/repos/gentoo/"$1".ebuild clean merge' bash "$d" >logs/"${d##*/}" 2>&1 || echo failed "$d"
done
bash build/batch.sh 25 24 28 27
