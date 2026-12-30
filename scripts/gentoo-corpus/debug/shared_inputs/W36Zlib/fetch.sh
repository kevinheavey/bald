#!/usr/bin/env bash
# Anonymous HTTPS only. Run with the Python environment from README.md.
set -euo pipefail
umask 077
debug=$(cd -- "$(dirname -- "$0")/../.." && pwd)
mkdir -- "${1:?supply a new private cache directory outside Git}"
cd -- "$1"

hub=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
rev=74401795299e7be1654b8dd0f72a8b41ab0f639e
root=$hub/resolve/$rev
src=$hub-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
tree=57dec8dc002a965c647f8d7acd4ffb459e7a31fc

fetch() {
    curl -qfsSL --proto '=https' --retry 3 --connect-timeout 30 --create-dirs "$1" -o "$2" "${@:3}"
}

# Only follow filenames from a pinned shard manifest. Keep complete copies
# of these two small parts for independent checks with debug/validate.py.
part() {
    local url=$root/gentoo-debug/$1/w001/part-01 dest=$2 sum=$3
    fetch "$url/SHA256SUMS" "$dest/SHA256SUMS"
    echo "$sum  $dest/SHA256SUMS" | sha256sum -c -
    while read -r digest path; do
        fetch "$url/$path" "$dest/$path"
    done < "$dest/SHA256SUMS"
    (cd "$dest" && sha256sum --quiet -c SHA256SUMS)
}
part recovery-20261230 pilot a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd
part recovery-20261229-b pool 007cee97735b379933ba6a0880298b8872a81e5b8722f694b1a46fe5d8af035f
for path in SHA256SUMS provenance.json recipes.json {invocations,packages,sources,licenses,objects,exclusions}.parquet \
    data/pack-00000.tar notices/zlib-1.4-LICENSE.txt; do
    fetch "$root/gentoo-debug/pilot-20261228/pilot/$path" "target/$path"
done
for path in SHA256SUMS {invocations,objects,packages,runtime,licenses}.parquet data/pack-00004.tar; do
    fetch "$root/$path" "root/$path"
done
echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  root/data/pack-00004.tar' | sha256sum -c -
base=856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843
tar -xOf root/data/pack-00004.tar "$base.zst" | zstd -dc --long=27 >base.tar
echo "$base  base.tar" | sha256sum -c -

# Ranges include tar headers and padding for libz, adler32.lo, and
# the remaining PIC objects, version script and target binary package.
fetch "$root/data/pack-00007.tar" 00007.slice -r 130757120-130816511 --max-filesize 59392
fetch "$root/data/pack-00058.tar" 00058.slice -r 8486912-8488959 --max-filesize 2048
fetch "$root/data/pack-00194.tar" 00194.slice -r 121609216-122025983 --max-filesize 416768

for path in SHA256SUMS {sources,configurations,variants}.parquet gentoo/licenses/ZLIB; do
    fetch "$src/$path" "src/$path"
done
fetch "https://codeload.github.com/gentoo/gentoo/tar.gz/$tree" tree.tgz
fetch https://distfiles.gentoo.org/distfiles/75/zlib-1.4.tar.xz dist/zlib-1.4.tar.xz
echo '4f11c512053d7bab8d9e9b89bde3575add3e4c50a383b42ef6cb837035fc5a7c  dist/zlib-1.4.tar.xz' | sha256sum -c -

# Independent verification material, outside the installed archive list.
fetch https://distfiles.gentoo.org/distfiles/57/zlib-1.4.tar.xz.asc verify/zlib-1.4.tar.xz.asc
fetch https://distfiles.gentoo.org/distfiles/01/openpgp-keys-madler-20220328.asc verify/openpgp-keys-madler-20220328.asc

# Reuse the anonymous inventory client. Only the debug invocation indexes
# are needed here. The extractor independently pins their combined digest.
python3 -B - "$debug" "$rev" <<'PY'
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, sys.argv[1])
from inventory import DATASET, fetch, tree

rev = sys.argv[2]
entries = [e for e in tree(DATASET, rev, "/gentoo-debug")
           if e["path"].endswith("/invocations.parquet")]
if len(entries) != 399:
    raise SystemExit("unexpected debug index count")
with ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(lambda e: fetch(Path("index"), DATASET, rev, e, False), entries))
PY
