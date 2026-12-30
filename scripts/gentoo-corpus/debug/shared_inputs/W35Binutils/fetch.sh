#!/usr/bin/env bash
# Populate a new, private mirror. Run extract_binutils.py to verify it offline.
set -euo pipefail
umask 077
if (( $# < 1 || $# > 2 )) || [[ -n ${2:-} && $2 != --with-signature ]]; then
    echo "usage: fetch.sh NEW_CACHE [--with-signature]" >&2
    exit 2
fi
mkdir -- "$1"
unset CDPATH
cd -- "$1"
hub=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
release=$hub/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
pilot=$release/gentoo-debug/recovery-20261230/w001/part-01
source=$hub-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394

download() {
    curl -qfsSL --proto '=https' --proto-redir '=https' --retry 3 --create-dirs \
        "$1" -o "$2" "${@:3}"
}

for f in SHA256SUMS provenance.json base-recipes.json {invocations,objects,packages,licenses}.parquet; do
    download "$pilot/$f" "pilot/$f"
done
for f in SHA256SUMS {objects,packages,licenses,runtime,invocations}.parquet data/pack-00004.tar; do
    download "$release/$f" "root/$f"
done
echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  root/data/pack-00004.tar' | sha256sum -c -
tar -xOf root/data/pack-00004.tar 856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.zst \
    | zstd -dc > base.tar

# Inclusive ranges from root objects.parquet. Keep the target GPKG separate.
range_object() {
    local start=${2%-*} end=${2#*-}
    download "$release/data/pack-$1.tar" "$3" --range "$2" --max-filesize "$((end - start + 1))"
}
range_object 00001 169573888-170083624 ranges/249d1434fc46c835d68d351a2a4ec8413b1265981b8e77150d8d6441a01bd03c.zst
range_object 00003 71362048-72030384 ranges/7058c889721a5880b66755967c2efee18449a79967b292ae20a7a88aa50ee507.zst
range_object 00051 172636672-172694070 ranges/fd01ea316a6e0e1414e83ed5567b964c9800667d5ca69c939a4d1f37c6058152.zst
range_object 00068 119267328-119284552 ranges/022ed3e5f982d64a6a9bfe30f3f55c81df3638813ee78567f303000848275e78.zst
range_object 00194 7993856-10042062 ranges/70bf588aab2df9657a3acfbe1749b42682a8a50c9adbb50c64709827e0fae354.zst

# Short spans containing the separate release build's local link inputs.
range_object 00188 345971200-349208772 target/00188-345971200
range_object 00188 360106496-360779842 target/00188-360106496
range_object 00194 7591936-7993206 target/00194-7591936
range_object 00194 10042880-12122353 target/00194-10042880

for f in SHA256SUMS {sources,configurations}.parquet \
    distfiles/{5e/binutils-2.47.tar.xz,0c/binutils-2.47-patches-1.tar.xz} \
    gentoo/sys-libs/binutils-libs/{Manifest,metadata.xml,binutils-libs-2.47.ebuild,files/binutils-libs-2.35.1-cet.patch} \
    gentoo/licenses/{GPL-3,LGPL-3,gcc-runtime-library-exception-3.1} \
    gentoo/eclass/{toolchain-funcs,flag-o-matic,dot-a,libtool,out-of-source-utils,multibuild,multilib,multilib-build,multilib-minimal,eapi9-pipestatus,verify-sig}.eclass; do
    download "$source/$f" "src/$f"
done

# Additional verification only. Neither file is in the installed A declaration.
if [[ ${2:-} == --with-signature ]]; then
    download https://ftp.gnu.org/gnu/binutils/binutils-2.47.tar.xz.sig signatures/binutils-2.47.tar.xz.sig
    key=openpgp-keys-nickc-ubuntu-20260609.asc
    download "https://distfiles.gentoo.org/distfiles/5c/$key" "signatures/$key"
fi
