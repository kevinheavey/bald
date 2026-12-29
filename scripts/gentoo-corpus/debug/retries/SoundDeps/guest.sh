#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
if [[ -f /seed/package.use ]]; then
    mkdir -p /etc/portage/package.use
    cp /seed/package.use /etc/portage/package.use/sounddeps
fi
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
if [[ $cpv == media-sound/ncmpcpp-0.10.1-r1 ]]; then
    # This build-only ebuild installs one aclocal macro, without compilation.
    tar xOf /seed/boost-m4-0.4_p20250404.tar.gz \
        boost.m4-c88f9d1d27707d85ba39fbaeedddddd505e76e6c/build-aux/boost.m4 \
        > /usr/share/aclocal/boost.m4
fi
if [[ $cpv == media-sound/jack-audio-connection-kit-0.125.0-r1 ]]; then
    patches=/etc/portage/patches/$cpv
    mkdir -p "$patches"
    cp /seed/jack-debug.patch "$patches/"
    echo "simd.lo: SIMD_CFLAGS = -O0 -g -pipe -msse -msse2 -m3dnow" >/seed/simd.mk
    cat >> /etc/portage/bashrc <<'EOF'
if [[ ${CATEGORY:-}/${PF:-} == media-sound/jack-audio-connection-kit-0.125.0-r1 && ${EBUILD_PHASE:-} == compile ]]; then
    export MAKEFILES=/seed/simd.mk
fi
EOF
fi
bash /seed/capture.sh "$cpv"
