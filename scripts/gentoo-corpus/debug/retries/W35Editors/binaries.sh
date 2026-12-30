#!/bin/bash
# Only locally staged, SHA-256 and BINPKGMD5 checked archives. Separate
# emerge calls keep --nodeps from reordering postinst tools before providers.
set -euo pipefail
test -f /.dockerenv
cd "$1/binpkgs"
first=() libs=() mime=() cache=() gtk=() last=()
for file in */*.gpkg.tar; do
    name=${file%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    [[ $prefix == "${name#*/}" || $prefix == "${name#*/}"-[0-9]* ]]
    dest=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dest"
    cp "$file" "$dest/$prefix.gpkg.tar"
    case "$name" in
        acct-group/*|app-eselect/*|dev-libs/glib-*|dev-libs/vala-common-*|dev-libs/icu-*) first+=("=$name") ;;
        x11-misc/shared-mime-info-*) mime+=("=$name") ;;
        x11-libs/gdk-pixbuf-*|media-libs/fontconfig-*|dev-util/gtk-update-icon-cache-*) cache+=("=$name") ;;
        x11-libs/gtk+-*|gui-libs/gtk-*) gtk+=("=$name") ;;
        app-editors/*|gui-libs/libgedit-*|dev-libs/libpeas-*|gui-libs/gtksourceview-*|\
        gui-libs/libadwaita-*|x11-libs/gtksourceview-*|x11-libs/vte-*|app-text/gspell-*|\
        app-text/libspelling-*) last+=("=$name") ;;
        *) libs+=("=$name") ;;
    esac
done
emaint binhost --fix
install_group() {
    if (( $# )); then
        emerge --oneshot --nodeps --usepkgonly --getbinpkg=n \
            --binpkg-changed-deps=n --binpkg-respect-use=n "$@"
    fi
}
install_group "${first[@]}"
install_group "${libs[@]}"
install_group "${mime[@]}"
for name in x11-libs/pango-1.58.2 x11-libs/cairo-1.18.4-r1 x11-misc/shared-mime-info-2.5.1; do
    test -s "/var/db/pkg/$name/BINPKGMD5"
done
pkg-config --modversion pango pangocairo cairo
test -s /usr/share/mime/mime.cache
echo "Pango, Cairo and shared-mime-info ready"
install_group "${cache[@]}"
install_group "${gtk[@]}"
install_group "${last[@]}"
