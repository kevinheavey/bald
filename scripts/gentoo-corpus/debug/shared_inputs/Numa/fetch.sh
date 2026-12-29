#!/usr/bin/env bash
# Download public inputs into a new scratch directory. Verify with extract.py.
set -euo pipefail
mkdir "$1"
cd "$1"
release=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
pilot=$release/gentoo-debug/recovery-20261230/w001/part-01
sources=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
get() {
    curl --fail --silent --show-error --location --retry 3 "$1" -o "$2" "${@:3}"
}
get "$pilot/provenance.json" provenance.json
get "$pilot/objects.parquet" objects.parquet
for name in objects invocations runtime packages licenses; do
    get "$release/$name.parquet" "root-$name.parquet"
done
for name in sources configurations; do
    get "$sources/$name.parquet" "src-$name.parquet"
done
for path in distfiles/37/numactl-2.0.19.tar.gz gentoo/sys-process/numactl/{Manifest,numactl-2.0.19.ebuild,files/numactl-2.0.18-numademo-cflags.patch} gentoo/licenses/{GPL-2,LGPL-2.1}; do
    get "$sources/$path" "${path##*/}"
done
get "$release/data/pack-00201.tar" dep.zst --range 192311296-192414414
get "$release/data/pack-00002.tar" lib.zst --range 179631616-179654416
