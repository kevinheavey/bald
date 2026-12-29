#!/usr/bin/env bash
# Download public fixtures only. Pass a fresh directory outside the checkout.
set -euo pipefail
mkdir -- "${1:?supply a new mirror directory}"
cd -- "$1"
root=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
pilot=$root/gentoo-debug/recovery-20261230/w001/part-01
src=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394

fetch() {
    curl -q -fsSL --retry 3 --create-dirs "$1" -o "$2"
}
for file in SHA256SUMS provenance.json; do
    fetch "$pilot/$file" "pilot/$file"
done
for file in invocations.parquet objects.parquet licenses.parquet; do
    fetch "$root/$file" "root/$file"
done
for file in SHA256SUMS sources.parquet gentoo/licenses/{BSD,BSD-2,GPL-2,LGPL-2.1,public-domain,0BSD,ISC,CC0-1.0} \
    gentoo/sys-libs/pam/{Manifest,pam-1.7.2.ebuild} gentoo/sys-libs/libxcrypt/{Manifest,libxcrypt-4.5.2-r1.ebuild} \
    gentoo/sys-libs/libxcrypt/files/libxcrypt-4.5.2-{const,getrandom}.patch \
    distfiles/d5/Linux-PAM-1.7.2.tar.xz distfiles/5d/libxcrypt-4.5.2-autotools.tar.xz; do
    fetch "$src/$file" "$file"
done

# Pinned objects.parquet ranges. extract.py verifies the uncompressed hashes.
mkdir blobs
unpack() {
    curl -q -fsSL --retry 3 -r "$2-$(( $2 + $3 - 1 ))" "$root/data/pack-0000$1.tar" -o "$2.zst"
    zstd -qd "$2.zst" -o "$4"
}
unpack 1 197180416 28470 blobs/197180416
unpack 2 259397632 5333 blobs/259397632
unpack 2 136491520 101387 blobs/136491520
unpack 4 512 492624410 base.tar
