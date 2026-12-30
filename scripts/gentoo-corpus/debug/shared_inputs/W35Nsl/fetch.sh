#!/usr/bin/env bash
# Cache just the public inputs used by owner_nsl.py. Keep the cache private.
set -euo pipefail
umask 077
mkdir -- "${1:?supply a fresh cache directory outside Git}"
cd -- "$1"

hub=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
root=$hub/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
pilot=$root/gentoo-debug/recovery-20261230/w001/part-01
src=$hub-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394

fetch() {
    curl -qfsSL --proto '=https' --retry 3 --create-dirs "$1" -o "$2" "${@:3}"
}

for path in SHA256SUMS provenance.json base-recipes.json recipes.json root-symlinks.json \
    {objects,invocations,packages,licenses,sources}.parquet; do
    fetch "$pilot/$path" "pilot/$path"
done
for path in SHA256SUMS {packages,licenses,runtime,invocations,objects}.parquet; do
    fetch "$root/$path" "root/$path"
done
for path in SHA256SUMS {sources,configurations,variants}.parquet distfiles/c4/libnsl-2.0.1.tar.xz \
    gentoo/licenses/{BSD,LGPL-2.1} \
    gentoo/net-libs/libnsl/{Manifest,libnsl-2.0.1.ebuild,metadata.xml,files/libnsl-1.3.0-rpath.patch} \
    gentoo/eclass/{out-of-source-utils,multibuild,toolchain-funcs,multilib,multilib-build,multilib-minimal,preserve-libs}.eclass; do
    fetch "$src/$path" "src/$path"
done

# Include tar headers and padding. The second range also covers the target GPKG.
fetch "$root/data/pack-00000.tar" 00000.slice --range 5074432-5086207
fetch "$root/data/pack-00147.tar" 00147.slice --range 345044480-345118719
fetch "$root/data/pack-00004.tar" root/data/pack-00004.tar
echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  root/data/pack-00004.tar' | sha256sum -c -
base=856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843
tar -xOf root/data/pack-00004.tar "$base.zst" | zstd -qd --long=27 -o base.tar
echo "$base  base.tar" | sha256sum -c -
