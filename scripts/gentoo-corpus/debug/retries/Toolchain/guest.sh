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
    last=()
    for file in "${deps[@]}"; do
        name=${file#/seed/binpkgs/}
        name=${name%.gpkg.tar}
        prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
        test -n "$prefix"
        dir=/var/cache/binpkgs/${name%%-[0-9]*}
        mkdir -p "$dir"
        cp "$file" "$dir/$prefix.gpkg.tar"
        # GTK's postinst runs gtk-query-immodules against Pango and X11.
        case "$name" in
            x11-libs/gtk+-*) last+=("=$name") ;;
            dev-lang/ghc-*) atoms=("=$name" "${atoms[@]}") ;;
            *) atoms+=("=$name") ;;
        esac
    done
    emaint binhost --fix
    grep "^CPV:" /var/cache/binpkgs/Packages
    emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "${atoms[@]}" "${last[@]}"
fi
case "$cpv" in
    dev-embedded/picp-0.6.8)
        # picsnoop uses struct termios and ioctl through the former glibc umbrella.
        mkdir -p /usr/local/include
        printf '%s\n' '#include <termios.h>' '#include <sys/ioctl.h>' > /usr/local/include/termio.h ;;
    dev-libs/libiconv-1.17)
        # loop_wchar.h uses an old-style declaration for mbrtowc.
        echo 'CPPFLAGS="-std=gnu17"' >> /etc/portage/make.conf ;;
    dev-lang/whitespace-0.4)
        emerge --oneshot --nodeps =app-text/dos2unix-7.5.6
        ghc-pkg recache
        ghc-pkg list
        echo 'HCFLAGS="-O0 -g"' >> /etc/portage/make.conf ;;
    dev-libs/libzia-4.75)
        emerge --oneshot --nodeps =x11-base/xorg-proto-2025.1
        pkg-config --modversion gtk+-3.0 sdl2 SDL2_ttf libpng gnutls ;;
    dev-util/maxcso-1.13.0)
        pkg-config --modversion libuv liblz4 zlib ;;
esac
# Keep DWARF for conditionally empty translation units.
case "$cpv" in
    dev-util/maxcso-1.13.0|dev-libs/libzia-4.75)
        sed -i 's/^ debug) flags="-O0 -g -pipe"/ debug) flags="-O0 -g -pipe -g3 -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types"/' /seed/compile.sh
        ;;
esac
bash /seed/capture.sh "$cpv"
