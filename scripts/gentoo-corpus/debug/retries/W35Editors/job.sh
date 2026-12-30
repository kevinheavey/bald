#!/bin/bash
# Run in a fresh clone of the prepared dependency image.
set -euo pipefail
cd /
test -f /.dockerenv
cpv=$(cat /job/packages)
chmod -R a+rX /job
install -m644 /job/distfiles/* /var/cache/distfiles/
cp /job/packages /seed/packages
install -Dm644 /job/package.use /etc/portage/package.use/w35
bash /seed/binaries.sh /job

case "$cpv" in
    app-editors/pluma-plugins-1.28.0-r1)
        # Only Pluma's public development files are needed. The upstream
        # Makefile lists the installed headers before its optional GVFS block.
        tar xf /job/pluma-1.28.1.tar.xz -C /tmp
        cd /tmp/pluma-1.28.1
        mapfile -t headers < <(sed -n '/^INST_H_FILES =/,/^$/p' pluma/Makefile.am |
            awk '/[.]h/{print "pluma/" $1}')
        test "${#headers[@]}" = 23
        install -d /usr/include/pluma
        install -m644 "${headers[@]}" /usr/include/pluma/
        sed -e 's|@prefix@|/usr|g;s|@exec_prefix@|${prefix}|g;s|@libdir@|/usr/lib64|g' \
            -e 's|@includedir@|${prefix}/include|g;s|@VERSION@|1.28.1|g' \
            data/pluma.pc.in > /usr/lib64/pkgconfig/pluma.pc
        files=$(LC_ALL=C sha256sum /usr/include/pluma/*.h /usr/lib64/pkgconfig/pluma.pc |
            LC_ALL=C sort -k2 | sha256sum)
        test "${files%% *}" = 2d1ec46b1ace13a48f6ea819cd35a74a7099a5d2aa0dd4218c60853ebaf5490a
        pkg-config --modversion pluma
        python3 -c 'import dbus, gi; gi.require_version("Vte", "2.91")'
        cd / ;;
    app-editors/gedit-plugins-49.0-r1) pkg-config --modversion gedit ;;
    app-editors/gedit-49.0-r1) pkg-config --modversion gtk+-3.0 libgedit-tepl-6 ;;
    app-editors/gnome-text-editor-50.1|app-text/gtranslator-51.0)
        pkg-config --modversion gtk4 gtksourceview-5 libadwaita-1 libspelling-1 ;;
    *) exit 2 ;;
esac

test ! -e /corpus
bash /seed/capture.sh "$cpv"
(cd /var/cache/distfiles && sha256sum -c /job/sources.sha256)
cp /job/sources.sha256 /corpus/
