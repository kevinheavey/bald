#!/bin/bash
# Only inside a fresh, network-disabled Gentoo container.
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
check_sources() {
    (cd /var/cache/distfiles && sha256sum --strict --check /seed/distfiles.sha256)
}
check_sources
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
install -Dm644 /seed/package.use /etc/portage/package.use/w35wx
mv /seed/binpkgs /var/cache/binpkgs
emaint binhost --fix

merge() {
    emerge --oneshot --nodeps --usepkgonly --getbinpkg=n --binpkg-changed-deps=n --binpkg-respect-use=n "$@"
}

early=() later=()
while read -r name; do
    case "$name" in
        x11-libs/gtk+-*) gtk="=$name" ;;
        app-text/gspell-*) gspell="=$name" ;;
        x11-libs/wxGTK-*) wx="=$name" ;;
        x11-misc/shared-mime-info-*) mime="=$name" ;;
        media-libs/fontconfig-*) fonts="=$name" ;;
        x11-libs/cairo-*) cairo="=$name" ;;
        x11-libs/pango-*) pango="=$name" ;;
        x11-libs/gdk-pixbuf-*) pixbuf="=$name" ;;
        dev-util/gtk-update-icon-cache-*|app-text/poppler-*|media-libs/libsdl-*) later+=("=$name") ;;
        *) early+=("=$name") ;;
    esac
done < /seed/dependencies
merge "${early[@]}"
merge "$mime" "$cairo" "$fonts" "$pango" "$pixbuf" "${later[@]}"

# GTK's postinst loads these libraries and needs the MIME database.
pkg-config --modversion cairo pango pangocairo shared-mime-info
test -s /usr/share/mime/mime.cache
command -v glib-genmarshal
command -v glib-mkenums
for tool in intltoolize intltool-merge itstool; do
    command -v "$tool" || echo "$tool absent"
done
merge "$gtk" "$gspell" "$wx"
pkg-config --modversion gtk+-3.0
command -v wx-config

cpv=$(cat /seed/packages)
# Root runs the OpenMP probes before the portage user compiles. Pre-create
# the shared hash directories so root's umask cannot block later captures.
if [[ $cpv == app-editors/wxhexeditor-0.24-r4 ]]; then
    hex='{0,1,2,3,4,5,6,7,8,9,a,b,c,d,e,f}'
    sed -i "/^bash \\/seed\\/compile.sh /i install -d -o portage -g portage /corpus/{hcache,store}/$hex$hex" /seed/capture.sh
fi
bash /seed/capture.sh "$cpv"
check_sources
# Retain the actual pre-install bytes privately for an independent comparison.
mkdir /corpus/reference
while read -r output; do
    mapfile -t paths < <(find "/var/tmp/portage/$cpv/work" -type f -name "$output")
    [[ ${#paths[@]} == 1 ]]
    install -m644 "${paths[0]}" "/corpus/reference/$output"
done < /seed/outputs
