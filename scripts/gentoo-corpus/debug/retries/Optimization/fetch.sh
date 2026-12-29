#!/bin/bash
# Public downloads only. No Docker or ebuild execution.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
cd "$1"
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
for f in compile.sh configure.sh capture.sh filter.py; do
    curl -qfsSL --retry 3 "$url/gentoo-debug/recovery-20261230/w001/part-01/build/$f" -o "$f"
done
curl -qfsSL --retry 3 "$url/packages.parquet" -o packages.parquet
curl -qfsSL --retry 3 https://codeload.github.com/gentoo/gentoo/tar.gz/57dec8dc002a965c647f8d7acd4ffb459e7a31fc -o tree.tgz
python3 -B "$here/retry.py" . --fetch-sources
curl -qfsSL --retry 3 "$url/data/pack-00004.tar" -o runtime.tar
echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  runtime.tar' | sha256sum -c -
tar xOf runtime.tar 856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.zst | zstd -dc --long=27 > base.tar
