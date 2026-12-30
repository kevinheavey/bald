#!/usr/bin/env bash
# Public inputs only. Use a new private cache outside Git.
set -euo pipefail
umask 077
mkdir -- "$1"
cd -- "$1"
root=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
sources=$root-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
root=$root/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
pilot=$root/gentoo-debug/recovery-20261230/w001/part-01
g20=$root/gentoo-debug/wave-20261228/g20

get() {
    curl -qfsSL --proto '=https' --retry 4 --create-dirs -o "$2" "${@:3}" "$1"
}

get "$pilot/SHA256SUMS" pilot/SHA256SUMS
echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  pilot/SHA256SUMS' | sha256sum -c -
while read -r digest name; do
    get "$pilot/$name" "pilot/$name"
done < pilot/SHA256SUMS
(cd pilot && sha256sum -c --quiet SHA256SUMS)

for name in SHA256SUMS provenance.json base-recipes.json {objects,invocations,licenses}.parquet data/pack-00000.tar; do
    get "$g20/$name" "g20/$name"
done
for name in SHA256SUMS {configurations,sources,variants}.parquet distfiles/30/libmnl-1.0.5.tar.bz2 \
    gentoo/net-libs/libmnl/{Manifest,metadata.xml,libmnl-1.0.5.ebuild} \
    gentoo/eclass/{verify-sig,eapi9-pipestatus}.eclass gentoo/licenses/LGPL-2.1; do
    get "$sources/$name" "src/$name"
done
for name in SHA256SUMS {invocations,objects,runtime,packages,licenses}.parquet data/pack-00004.tar; do
    get "$root/$name" "$name"
done
# Include the tar headers and padding. The second range covers six adjacent members.
get "$root/data/pack-00009.tar" data/shared.range --range 18123776-18132479 --max-filesize 8704
get "$root/data/pack-00147.tar" data/target.range --range 337885696-337920511 --max-filesize 34816

# Single GPKG members for the installed outputs that opened libmnl.
# Each triple is the pack number, payload offset and zstd size from objects.parquet.
consumer() {
    local start=$(( $2 - 512 )) size=$(( (1 + ($3 + 511) / 512) * 512 ))
    get "$root/data/pack-$1.tar" "data/consumers/$1-$2.range" \
        --range "$start-$(( start + size - 1 ))" --max-filesize "$size"
}
consumer 00085 35841536 2454412
consumer 00143 170169344 5985314
consumer 00145 188581376 224296
consumer 00145 214363648 158001
consumer 00145 215944704 27682
consumer 00145 216100864 494300
consumer 00145 217890816 131627
consumer 00147 340867584 26464
consumer 00147 340900352 86642
consumer 00147 341057536 26353
consumer 00147 341089280 26439
consumer 00147 341138432 33010
consumer 00147 341174272 36038
consumer 00147 341531136 112449
consumer 00149 388155904 561684
consumer 00150 249173504 125345
consumer 00154 341349888 55954
consumer 00183 162190336 409400
consumer 00183 215016960 3451639
consumer 00183 296069120 1471365

echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  data/pack-00004.tar' | sha256sum -c -
tar -xOf data/pack-00004.tar | zstd -dc > base.tar
echo '856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843  base.tar' | sha256sum -c -
