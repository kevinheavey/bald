#!/usr/bin/env bash
# Anonymous download into a fresh private cache outside the checkout.
set -euo pipefail
umask 077
mkdir "${1:?supply a new cache directory}"
cd "$1"
hf=https://huggingface.co/datasets/kheavey
release=$hf/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
src=$hf/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
pilot=$release/gentoo-debug/recovery-20261230/w001/part-01
get() {
    curl -q -fsSL --retry 4 "$1" -o "${2:-${1##*/}}"
}
get "$pilot/SHA256SUMS"
get "$pilot/provenance.json"
get "$release/SHA256SUMS" release-SHA256SUMS
for index in objects invocations licenses runtime; do
    get "$release/$index.parquet"
done
get "$src/SHA256SUMS" src-SHA256SUMS
get "$src/sources.parquet"
get "$src/distfiles/cc/lz4-1.11.1.tar.gz"
get "$src/distfiles/45/zstd-1.6.0.tar.gz"
get "$src/gentoo/app-arch/zstd/files/zstd-1.5.4-no-find-valgrind.patch"
for license in GPL-2 BSD BSD-2; do
    get "$src/gentoo/licenses/$license" "src-$license"
done

# Pinned objects.parquet byte ranges. Verify decompressed bytes in extract.py.
object() {
    curl -q -fsSL --retry 4 -r "$2-$(( $2 + $3 - 1 ))" \
        "$release/data/pack-$1.tar" -o "$4.zst"
    zstd -dc "$4.zst" > "$4"
}
object 00004 512 492624410 base.tar
object 00201 397286400 205661 lz4.gpkg
object 00005 101560832 89518 lz4.so
object 00008 289681408 301031 zstd.so
