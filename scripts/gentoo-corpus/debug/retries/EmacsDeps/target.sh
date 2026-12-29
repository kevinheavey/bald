#!/bin/bash
set -euo pipefail
test -f /.dockerenv
cpv=$1
grep -Fxq "$cpv" /seed/packages
install_binary() {
    local file=/seed/binpkgs/$1.gpkg.tar dir=/var/cache/binpkgs/${1%%-[0-9]*} prefix
    # GPKG filenames use the internal build ID.
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    test -n "$prefix"
    install -Dm644 "$file" "$dir/$prefix.gpkg.tar"
    emaint binhost --fix
    emerge --binpkg-changed-deps=n --binpkg-respect-use=n -1 --nodeps -K "=$1"
}
case "$cpv" in
    app-emacs/emms-24)
        emerge -1 --nodeps =dev-libs/utfcpp-4.0.6
        install_binary media-libs/taglib-2.3.2-r1 ;;
    app-emacs/vterm-*)
        test -f /usr/include/emacs-module.h
        install_binary dev-libs/libvterm-0.3.3 ;;
esac
bash /seed/capture.sh "$cpv"
