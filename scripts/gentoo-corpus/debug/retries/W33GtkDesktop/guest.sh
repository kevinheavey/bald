#!/bin/bash
# Only inside an offline disposable guest.
set -euo pipefail
cd /
[[ -f /.dockerenv && -f /seed/packages ]]
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
cpv=$(cat /seed/packages)

# Keep the GPKG build IDs. Merge through Portage so collect.py sees ownership,
# USE and BINPKGMD5. GTK's cache update needs Pango and X11 installed first.
atoms=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    name=${file#/seed/binpkgs/}
    name=${name%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    [[ $prefix == "${name#*/}"-[0-9]* ]]
    dir=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    case "$name" in
        x11-libs/gtk+-*) gtk="=$name" ;;
        *) atoms+=("=$name") ;;
    esac
done
emaint binhost --fix
emerge --oneshot --nodeps --usepkgonly --binpkg-changed-deps=n --binpkg-respect-use=n "${atoms[@]}" "$gtk"
mapfile -t support < /seed/support
emerge --oneshot --nodeps "${support[@]}"
pkg-config --modversion gtk+-3.0 glib-2.0 xproto shared-mime-info egl gl
pkg-config --print-errors --cflags --libs gtk+-3.0
case "$cpv" in
    x11-misc/obconf-*) pkg-config --modversion obrender-3.5 obt-3.5 libstartup-notification-1.0 sm ice ;;
    x11-misc/notification-daemon-*) command -v gdbus-codegen ;;
esac
bash /seed/capture.sh "$cpv"
# Bind the compile observation to the bytes still in Portage's distdir.
read -r archive < /corpus/archives
cd /var/cache/distfiles
sha256sum -- "$archive" > /corpus/archive.sha256
