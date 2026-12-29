#!/bin/bash
# Invoked only in a fresh offline release container by retry.py.
set -euo pipefail
cd /job
export CATEGORY=${1%/*} PF=${1#*/} EBUILD_PHASE=compile
export CFLAGS="-O0 -g -pipe" CXXFLAGS="-O0 -g -pipe"
export LDFLAGS="-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs"
if [[ -f dep.gpkg ]]; then
    tar -xOf dep.gpkg --wildcards '*/image.tar.xz' |
        tar -xJf - --no-same-owner --strip-components=1 --keep-directory-symlink -C /
fi
mkdir -p /etc/corpus /corpus/records/links /job/bin
echo bfd >/etc/corpus/mode
chmod +x bin/ld
export CC="gcc -B/job/bin/"
tar --no-same-owner -xf build/distfiles/*
case "$PF" in
btf-1.2.6|ldl-2.2.6-r1)
    echo "cc2c81af209c591052e9dc577e9d421a1383c645d3291509ac1c2ed88644a051  /usr/lib64/libsuitesparseconfig.so" | sha256sum -c -
    pkg-config --modversion suitesparseconfig
    cd "${PF%-r1}"
    args=(--disable-static --prefix=/usr --libdir=/usr/lib64)
    if [[ $PF == ldl-* ]]; then args+=(--without-doc); fi
    EBUILD_PHASE=configure ./configure "${args[@]}"
    # Expose the same whole-archive members as direct DWARF inputs.
    lib=lib${PF%%-*}
    make -j2 "${lib}_la_LIBADD=\$(${lib}l_la_OBJECTS) \$(${lib}i_la_OBJECTS) \$(SUITESPARSECONFIG_LIBS)"
    targets=(Source/.libs/lib${PF%%-*}.so.0.0.0)
    ;;
cgcode-1.0-r2)
    echo "62e5eb643f32df6f99847f9ba6b419df2191adea62a442fffba47df6fd4f2a88  /usr/lib64/libblas.so" | sha256sum -c -
    blas=$(pkg-config --libs blas)
    cd cgcode
    patch -p1 --fuzz=0 < ../tree/sci-libs/cgcode/files/1.0-gentoo.patch
    printf '\nF77 = gfortran -B/job/bin/\nFFLAGS = %s\nBLASLIBS = %s\n' \
        "$CFLAGS -fno-strict-aliasing -fallow-argument-mismatch" "$blas" >>make.inc
    make -j2
    targets=(src/libcgcode.so.1.0 goos good)
    ;;
calc-2.13.0.1)
    CFLAGS+=" -std=gnu17"
    curses=$(pkg-config --libs ncurses)
    cd "$PF"
    for fix in RPATH respect-LDFLAGS; do
        patch -p1 --fuzz=0 < "../tree/sci-mathematics/calc/files/$PF-$fix.patch"
    done
    ln -sf libcustcalc.so.2.13.0.1 custom/libcustcalc.so
    make -j1 ARCH_CFLAGS= CC="$CC" DEBUG="$CFLAGS" LDFLAGS="$LDFLAGS" EXTRA_LDFLAGS="$LDFLAGS" \
        CALCPAGER=less USE_READLINE=-DUSE_READLINE \
        READLINE_LIB="-lreadline -lhistory $curses -L$PWD/custom -lcustcalc" all
    targets=(calc libcalc.so.2.13.0.1 custom/libcustcalc.so.2.13.0.1)
    ;;
*) exit 2 ;;
esac
for target in "${targets[@]}"; do
    readelf -SW "$target" | grep ' \.debug_info '
    sha256sum "$target"
done
