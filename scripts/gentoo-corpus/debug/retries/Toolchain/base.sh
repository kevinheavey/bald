#!/usr/bin/env bash
set -euo pipefail
mkdir -p "$1"
cd "$1"
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/data/pack-00004.tar
if [[ ! -f pack-00004.tar ]]; then
    curl -qfsSL --retry 3 "$url" -o pack-00004.tar
fi
echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  pack-00004.tar' | sha256sum -c -
digest=856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843
tar -xOf pack-00004.tar "$digest.zst" | zstd -dc --long=27 >base.tar
echo "$digest  base.tar" | sha256sum -c -
