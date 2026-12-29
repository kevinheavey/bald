#!/bin/bash
set -euo pipefail
sha256sum -c checksums
A=$(cat archive)
echo "compile input A=$A"
mkdir src
tar -xf "distfiles/$A" -C src --strip-components=1
cd src
export CFLAGS="-O0 -g -pipe" CXXFLAGS="-O0 -g -pipe"
export LDFLAGS="-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs"
apply() { patch --batch -p1 < "../files/$1.patch"; }
case "$A" in
    enblend-4.2.0_p20240424.tar.xz)
        for p in doc-install-dir-fix less-logging; do apply "enblend-4.2.0_p20240424-$p"; done
        for p in cmake gcc-10 doc-scaleable-fonts; do apply "enblend-4.2.0_p20161007-$p"; done
        sed -i '/SET(CMAKE_BUILD_TYPE Release CACHE/d' CMakeLists.txt
        cmake -S . -B build -DCMAKE_BUILD_TYPE=Debug -DENABLE_SSE2=yes \
            -DENABLE_DMALLOC=no -DDOC=no -DENABLE_OPENMP=yes -DENABLE_TCMALLOC=no
        cmake --build build -j1 --verbose --target enblend enfuse
        outputs=(build/bin/enblend build/bin/enfuse)
        ;;
    gozer-0.7.tar.gz)
        apply gozer-0.7-fix-build-system
        apply gozer-0.7-fix-build-with-clang16
        mv configure.in configure.ac
        autoreconf -fi
        ./configure --prefix=/usr
        make -j2
        outputs=(src/gozer)
        ;;
    maim-5.8.1.tar.gz)
        cmake -S . -B build -DCMAKE_BUILD_TYPE=Debug -DMAIM_UNICODE=no
        cmake --build build -j2 --verbose --target maim
        outputs=(bin/maim)
        ;;
    sxiv-26.tar.gz)
        apply sxiv-25-makefile
        make V=1 CC=gcc HAVE_LIBEXIF=0 HAVE_GIFLIB=0
        outputs=(sxiv)
        ;;
    xfitsview2.2.tgz)
        apply xfitsview-2.2-build_system
        find . -name '*old.c' -delete
        AR=ar ./configure --prefix=/usr
        make -j1 AR=ar CFLAG="$CFLAGS"
        outputs=(XFITSview)
        ;;
    *) exit 1 ;;
esac
for output in "${outputs[@]}"; do
    readelf --debug-dump=info --dwarf-depth=1 "$output" | awk -f ../flags.awk
    sha256sum "$output"
done
