#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
shopt -s nullglob
deps=(/seed/binpkgs/*/*.gpkg.tar)
if (( ${#deps[@]} )); then
    atoms=()
    for file in "${deps[@]}"; do
        name=${file#/seed/binpkgs/}
        name=${name%.gpkg.tar}
        prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
        test -n "$prefix"
        dir=/var/cache/binpkgs/${name%%-[0-9]*}
        mkdir -p "$dir"
        cp "$file" "$dir/$prefix.gpkg.tar"
        atoms+=("=$name")
    done
    emaint binhost --fix
    grep "^CPV:" /var/cache/binpkgs/Packages
    emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "${atoms[@]}"
fi
# Stabilize cmdline.c's build timestamp and the 15 static archive indexes.
if [[ $cpv == media-video/dvbsnoop-1.4.50-r3 ]]; then
    cat >>/etc/portage/bashrc <<'SH'
if [[ ${CATEGORY:-}/${PF:-} == media-video/dvbsnoop-1.4.50-r3 && ${EBUILD_PHASE:-} == compile ]]; then
    export SOURCE_DATE_EPOCH=1797294505
    export MAKEFLAGS='ARFLAGS=crD RANLIB=x86_64-pc-linux-gnu-ranlib\ -D'
fi
SH
fi
bash /seed/capture.sh "$cpv"
python3 /seed/check_video.py "$cpv"
