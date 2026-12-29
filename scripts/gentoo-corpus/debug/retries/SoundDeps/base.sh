#!/usr/bin/env bash
# Anonymous download, outside the offline runner.
set -euo pipefail
cd "$1"
base=856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843
if [[ ! -e base.pack ]]; then
    curl -qfsSL --retry 3 'https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/data/pack-00004.tar' -o base.pack.part
    mv base.pack.part base.pack
fi
echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  base.pack' | sha256sum -c -
tar xOf base.pack "$base.zst" | zstd -dc --long=27 > base.tar.part
echo "$base  base.tar.part" | sha256sum -c -
mv base.tar.part base.tar
