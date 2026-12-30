#!/bin/bash
# Invoked only in the disposable container.
set -euo pipefail
cd /
test -f /.dockerenv
cpv=$(cat /seed/packages)
mkdir -p /var/db/repos
mv /tree /var/db/repos/gentoo
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
install -Dm644 /seed/package.use /etc/portage/package.use/w33sound

# Keep the published build variant of each GPKG. GTK updates its cache
# during postinst and needs the other X11 libraries in place first.
atoms=()
last=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    name=${file#/seed/binpkgs/}
    name=${name%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    test -n "$prefix"
    dir=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    if [[ $name == x11-libs/gtk+-* ]]; then
        last+=("=$name")
    else
        atoms+=("=$name")
    fi
done
emaint binhost --fix
emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly \
    "${atoms[@]}" "${last[@]}"
emerge --oneshot --nodeps --usepkg=n =x11-base/xorg-proto-2025.1
# Only the pkg-config metadata is required by GdkPixbuf. Meson writes it
# at configure time, before any MIME utilities are built or installed.
if [[ -f /seed/distfiles/shared-mime-info-2.5.1.tar.bz2 ]]; then
    ebuild /var/db/repos/gentoo/x11-misc/shared-mime-info/shared-mime-info-2.5.1.ebuild clean configure
    pc=(/var/tmp/portage/x11-misc/shared-mime-info-2.5.1/work/*-build/shared-mime-info.pc)
    install -Dm644 "${pc[0]}" /usr/share/pkgconfig/shared-mime-info.pc
    echo 'a3542623da87212503a5fba1a9842f8d5955166945f80819961454159e9b9112  /usr/share/pkgconfig/shared-mime-info.pc' | sha256sum -c -
    pkg-config --modversion shared-mime-info egl gl gtk+-3.0
fi
# Horgand uses AC_CHECK_PROG for aconnect. Make the real utility
# available for the path lookup without executing it.
if [[ -f /seed/distfiles/alsa-utils-1.2.16.tar.bz2 ]]; then
    ebuild /var/db/repos/gentoo/media-sound/alsa-utils/alsa-utils-1.2.16.ebuild clean compile
    install -m755 /var/tmp/portage/media-sound/alsa-utils-1.2.16/work/alsa-utils-1.2.16/seq/aconnect/aconnect /usr/bin/
    sha256sum /usr/bin/aconnect
fi
bash /seed/capture.sh "$cpv"
# Each of these five CPVs has a single compile-phase distfile.
read -r archive _ </corpus/archives
sha256sum <"/var/cache/distfiles/$archive" | cut -d' ' -f1 >/corpus/archive.sha256
