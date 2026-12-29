#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
# Multiple gen68k jobs otherwise overwrite the same generated source files.
if [[ $cpv == games-emulation/generator-0.35_p4-r1 ]]; then
    echo 'MAKEOPTS="-j1"' >> /etc/portage/make.conf
fi
# configure.in appends -O3 after the requested flags. Preserve its SDL defines.
if [[ $cpv == games-emulation/gngb-20060309-r2 ]]; then
    # Use the ebuild's existing non-inlining branch for GCC at -O0 too.
    # GNU89 extern inline does not emit out-of-line definitions.
    mkdir -p "/etc/portage/patches/$cpv"
    cat > "/etc/portage/patches/$cpv/debug-inline.patch" <<'PATCH'
--- a/src/global.h
+++ b/src/global.h
@@ -25,5 +25,5 @@
-#ifdef __clang__
+#if defined(__clang__) || !defined(__OPTIMIZE__)
 #define __inline__
 #else
 #define __inline__ inline
 #endif
PATCH
    cat >> /etc/portage/bashrc <<'EOF'
if [[ ${CATEGORY:-}/${PF:-} == games-emulation/gngb-20060309-r2 && ${EBUILD_PHASE:-} == compile ]]; then
    export MAKEFLAGS='CFLAGS=-O0\ -g\ -pipe\ -g3\ -fno-eliminate-unused-debug-symbols\ -fno-eliminate-unused-debug-types\ -std=gnu89\ -DSDL_YUV\ -I/usr/include/SDL\ -D_GNU_SOURCE=1\ -D_REENTRANT\ -Wall\ -Wno-unused'
fi
EOF
fi
if [[ -d /etc/portage/package.use ]]; then
    cp /seed/package.use /etc/portage/package.use/game-deps
else
    cat /seed/package.use >> /etc/portage/package.use
fi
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
if [[ -f /seed/xorgproto-2025.1.tar.xz ]]; then
    tar -xJf /seed/xorgproto-2025.1.tar.xz -C /usr/include --strip-components=2 xorgproto-2025.1/include/X11
fi
bash /seed/capture.sh "$cpv"
