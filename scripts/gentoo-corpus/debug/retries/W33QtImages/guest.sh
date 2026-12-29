#!/bin/bash
# Runs only in a fresh, offline guest.
set -euo pipefail
cd /
mkdir -p /var/db/repos
mv /qt-tree /var/db/repos/gentoo
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
sha256sum -c /seed/inputs.sha256
if [[ -d /etc/portage/package.use ]]; then
    cp /seed/package.use /etc/portage/package.use/w33-qt-images
else
    cat /seed/package.use >> /etc/portage/package.use
fi

# As in retries/Qt, install the selected binaries through Portage so that
# collect.py can recover their file owners and BINPKGMD5 from the VDB.
atoms=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    name=${file#/seed/binpkgs/}
    name=${name%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    test -n "$prefix"
    dir=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    atoms+=("=$name")
done
emaint binhost --fix
emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps \
    --usepkgonly --jobs=3 "${atoms[@]}"

cpv=$(cat /seed/packages)
target=$(cat /seed/target)
if [[ -f /seed/qt-images.conf ]]; then
    install -m644 /seed/qt-images.conf /etc/portage/env/qt-images.conf
    echo "=$cpv qt-images.conf" > /etc/portage/package.env/qt-images
fi
bash /seed/capture.sh "$cpv"
sha256sum -c /seed/inputs.sha256
mapfile -t outputs < <(find "/var/tmp/portage/$cpv/work" -type f -name "$target")
test "${#outputs[@]}" = 1
printf '%s\n' "${outputs[0]}" > /corpus/final.path
install -m644 "${outputs[0]}" /corpus/final.elf
