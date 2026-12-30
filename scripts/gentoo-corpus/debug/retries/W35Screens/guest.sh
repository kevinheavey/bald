#!/usr/bin/env bash
# Runs only in the disposable Gentoo build container.
set -euo pipefail
cd /
repo=/var/db/repos/gentoo
mkdir -p "$repo"
tar xf /tree.tar -C "$repo"
chmod -R a+rX "$repo" /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
mkdir -p /etc/portage/package.use
cp /seed/package.use /etc/portage/package.use/screens

binary() {
    emerge --oneshot --nodeps --usepkgonly --binpkg-changed-deps=n --binpkg-respect-use=n "$@"
}
source_build() {
    emerge --oneshot --nodeps --usepkg=n "$@"
}

# GTK populates its input-method cache at merge time. Its providers must
# already work, even though the offline merges use --nodeps.
early=()
later=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    name=${file#/seed/binpkgs/}
    name=${name%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    [[ -n $prefix && $prefix != */* ]]
    dir=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dir"
    mv "$file" "$dir/$prefix.gpkg.tar"
    case "$name" in
        x11-libs/gtk+-*) gtk="=$name" ;;
        x11-libs/gdk-pixbuf-*) pixbuf="=$name" ;;
        dev-libs/libpeas-*|mate-base/*|gnome-base/*|gui-libs/*) later+=("=$name") ;;
        *) early+=("=$name") ;;
    esac
done
emaint binhost --fix
binary --jobs=3 "${early[@]}"
mapfile -t before </seed/before
if (( ${#before[@]} )); then source_build "${before[@]}"; fi
if [[ $cpv == media-gfx/fotowall-* ]]; then
    pkg-config --modversion Qt6Widgets Qt6Network Qt6Svg Qt6OpenGL Qt6Xml
else
    glib-mkenums --version
    glib-genmarshal --version
    glib-compile-resources --version
    pkg-config --modversion pango pangocairo cairo shared-mime-info
    test -s /usr/share/mime/mime.cache
    binary "$pixbuf"
    binary "$gtk"
    if (( ${#later[@]} )); then binary "${later[@]}"; fi
    pkg-config --modversion gtk+-3.0
    pkg-config --cflags --libs gtk+-3.0
    mapfile -t after </seed/after
    if (( ${#after[@]} )); then source_build "${after[@]}"; fi
    if [[ $cpv != media-gfx/gnome-screenshot-* ]]; then itstool --version; fi
    if [[ $cpv == media-gfx/gthumb-* ]]; then appstreamcli --version; fi
fi

for tool in glib-mkenums glib-genmarshal intltool-update intltool-merge itstool; do
    printf '%s: ' "$tool"
    command -v "$tool" || echo absent
done

# Keep introspection USE at configure time. Avoid generating GIR by
# launching EOM (--program=./eom) or scanning the freshly linked libeog.
cat >>/etc/portage/bashrc <<'HOOK'
if [[ ${EBUILD_PHASE:-} == compile ]]; then
    case ${CATEGORY:-}/${PF:-} in
        media-gfx/eom-1.28.1) export MAKEFLAGS='gir_DATA= typelib_DATA= INTROSPECTION_SCANNER=/bin/false' ;;
        media-gfx/eog-50.4)
            export NINJAOPTS='-j4 src/eog src/libeog.so plugins/libfullscreen.so plugins/libreload.so plugins/libstatusbar-date.so' ;;
    esac
fi
HOOK
(cd /var/cache/distfiles && sha256sum -c /seed/target.sha256)
bash /seed/capture.sh "$cpv"
