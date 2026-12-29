#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
if [[ -f /seed/dependency ]]; then
    dep=$(cat /seed/dependency)
    prefix=$(tar tf /seed/dep.gpkg.tar | sed -n '1s@/gpkg-1$@@p')
    test -n "$prefix"
    dir=/var/cache/binpkgs/${dep%%-[0-9]*}
    mkdir -p "$dir"
    cp /seed/dep.gpkg.tar "$dir/$prefix.gpkg.tar"
    emaint binhost --fix
    emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "=$dep"
fi
case $cpv in
    mail-filter/spamprobe-1.4d-r3)
        mkdir -p /etc/portage/package.use
        echo "=$cpv berkdb" > /etc/portage/package.use/storage
        test -f /usr/include/db.h
        test -f /usr/lib64/libdb.so ;;
    sys-apps/duc-1.4.5)
        pkg-config --exists tokyocabinet ncurses ;;
esac
bash /seed/capture.sh "$cpv"
