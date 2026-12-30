#!/usr/bin/env bash
# Only inside the fresh, network-disabled Gentoo guest.
set -euo pipefail
[[ -f /.dockerenv && -f /seed/packages ]]
cd /
mkdir -p /var/db/repos
mv /tree /var/db/repos/gentoo
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
cp /seed/package.use /etc/portage/package.use/terminal
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -

early=() graphics=() pixbuf=() gtk=() late=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    name=${file#/seed/binpkgs/}
    name=${name%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    [[ $prefix == "${name#*/}"-[0-9]* && $prefix != */* ]]
    dir=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    case "$name" in
        x11-libs/cairo-*|x11-libs/pango-*|x11-misc/shared-mime-info-*) graphics+=("=$name") ;;
        x11-libs/gdk-pixbuf-*|dev-util/gtk-update-icon-cache-*) pixbuf+=("=$name") ;;
        x11-libs/gtk+-*) gtk+=("=$name") ;;
        x11-libs/vte-*|gui-libs/*|xfce-base/*|gnome-base/*) late+=("=$name") ;;
        *) early+=("=$name") ;;
    esac
done
emaint binhost --fix
install_group() {
    emerge --getbinpkg=n --binpkg-changed-deps=n --binpkg-respect-use=n \
        --oneshot --nodeps --usepkgonly --jobs=2 "$@"
}
install_group "${early[@]}"
install_group "${graphics[@]}"
pkg-config --print-errors --exists cairo pango pangocairo shared-mime-info
test -s /usr/share/mime/mime.cache
install_group "${pixbuf[@]}"
install_group "${gtk[@]}"
install_group "${late[@]}"
pkg-config --print-errors --modversion gtk+-3.0 vte-2.91
for tool in glib-mkenums glib-genmarshal glib-compile-resources gdbus-codegen; do
    command -v "$tool"
done
glib-mkenums --version
glib-genmarshal --version
case "$cpv" in
    x11-terms/gnome-*|x11-terms/mate-*)
        # No matching release binary for either tool. Build both before
        # the pilot switches compiler flags and begins recording links.
        for dep in dev-python/cython-3.3.1 dev-python/lxml-6.1.3; do
            emerge --usepkg=n --getbinpkg=n --oneshot --nodeps --quiet-build=n "=$dep"
        done
        itstool --version
        ;;
    x11-terms/tilda-*)
        intltoolize --version
        intltool-merge --version
        ;;
    x11-terms/xfce4-*) pkg-config --print-errors --exists gtk-layer-shell-0 wayland-client ;;
esac
bash /seed/capture.sh "$cpv"
python3 -B /verify.py save
