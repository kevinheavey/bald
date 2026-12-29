#!/bin/bash
# Invoked inside a disposable container with the verified bundle on stdin.
set -euo pipefail
test -f /.dockerenv
cd "$(mktemp -d)"
tar -xf -
sha256sum -c checksums
export CFLAGS="$(cat cflags)" CXXFLAGS="-O0 -g -pipe" CC=gcc PKG_CONFIG=pkg-config
export LDFLAGS="-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs"
unset USE_XINERAMA
pkg-config --modversion $(cat modules)
archive=$(echo distfiles/*.tar.gz)
tar -xzf "$archive"
patches=$PWD/files
cd "$(basename "$archive" .tar.gz)"
apply() { patch --batch --fuzz=0 -p1 < "$patches/$1.patch"; }
case "$1" in
    app-editors/curses-hexedit-0.9.7-r1)
        apply curses-hexedit-0.9.7-fno-common
        apply curses-hexedit-0.9.7-ncurses-pkg-config
        apply curses-hexedit-0.9.7-ncurses-opaque
        autoreconf -fi
        ./configure --program-prefix=curses-
        binary=src/hexedit ;;
    app-text/pspresent-1.3-r2)
        apply pspresent-1.3-makefile
        binary=pspresent ;;
    x11-misc/grabc-1.1-r3)
        apply grabc-1.1-makefile
        binary=grabc ;;
    x11-misc/gxmessage-3.4.3)
        ./configure
        binary=gxmessage ;;
    x11-plugins/astime-2.8-r3)
        apply astime-2.8-respect-ldflags
        apply astime-2.8-remove-double-config.h-autotools
        apply astime-2.8-fix-implicit-function-decl
        (cd autoconf && autoreconf -fi && cp configure ..)
        ./configure --disable-jpeg --with-xpm-library="/usr/lib/$(gcc -print-multiarch)"
        binary=astime ;;
    x11-plugins/wmcalc-0.7)
        ./configure
        binary=wmcalc ;;
    *) exit 2 ;;
esac
make V=1
readelf --debug-dump=info "$binary" > dwarf
grep DW_AT_producer dwarf > producers
cat producers
if grep -Ev ' -O0( |$)' producers || grep -Ev ' -g3?( |$)' producers; then
    exit 1
fi
