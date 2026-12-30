#!/usr/bin/env bash
# Anonymous public inputs only. Recheck the cache offline with extract_cares.py.
set -euo pipefail
umask 077
mkdir -- "${1:?usage: bash fetch.sh NEW_CACHE}"
cd -- "$1"

hub=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
release=$hub/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
sources=$hub-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
pilot=$release/gentoo-debug/recovery-20261230/w001/part-01
observed=$release/gentoo-debug/recovery-20261229/w037/part-03
tree=https://raw.githubusercontent.com/gentoo/gentoo/57dec8dc002a965c647f8d7acd4ffb459e7a31fc
dist=https://distfiles.gentoo.org/distfiles
upstream=https://github.com/c-ares/c-ares/releases/download/v1.34.9
file=c-ares-1.34.9.tar.gz

download() {
    curl -qfsSL --proto '=https' --retry 3 --create-dirs -o "$2" "${@:3}" "$1"
}

for name in SHA256SUMS provenance.json invocations.parquet objects.parquet \
            sources.parquet licenses.parquet; do
    download "$pilot/$name" "pilot/$name"
    download "$observed/$name" "observed/$name"
done
for name in base-recipes.json recipes.json packages.parquet; do
    download "$pilot/$name" "pilot/$name"
done
for name in installed-sources.json input-owners.json notices/$file-{AUTHORS,LICENSE.md}.txt; do
    download "$observed/$name" "observed/$name"
done
for name in SHA256SUMS {invocations,objects,packages,licenses,runtime}.parquet data/pack-00004.tar; do
    download "$release/$name" "$name"
done
echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  data/pack-00004.tar' | sha256sum -c -
base=856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843
tar -xOf data/pack-00004.tar "$base.zst" | zstd -dc > base.tar
echo "$base  base.tar" | sha256sum -c -

# Include the tar header immediately before each first indexed frame.
download "$release/data/pack-00007.tar" data/00007.range --range 114842112-114962023
download "$release/data/pack-00144.tar" data/00144.range --range 311616000-314010123
download "$observed/data/pack-00000.tar" observed/library.range --range 60941824-61061735

for name in SHA256SUMS {configurations,sources,variants}.parquet gentoo/licenses/{MIT,ISC,BSD,APSL-2}; do
    download "$sources/$name" "src/$name"
done
for ec in edob edo toolchain-funcs libtool out-of-source-utils multibuild multilib \
          multilib-build multilib-minimal eapi9-pipestatus verify-sig; do
    download "$sources/gentoo/eclass/$ec.eclass" "src/gentoo/eclass/$ec.eclass"
done
for name in net-dns/c-ares/{Manifest,c-ares-1.34.9.ebuild,metadata.xml} \
            sec-keys/openpgp-keys-bradhouse/Manifest; do
    download "$tree/$name" "tree/$name"
done
for name in "$file" "$file.asc"; do
    download "$upstream/$name" "upstream/$name"
done
download "$dist/f3/$file" "distfiles/$file"
download "$dist/8a/$file.asc" "distfiles/$file.asc"
key=openpgp-keys-bradh352-github-20260703.asc
download "$dist/92/$key" "distfiles/$key"
