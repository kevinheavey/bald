#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
emerge --oneshot --nodeps =app-eselect/eselect-guile-20250224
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
emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "${atoms[@]}"
guile --version
# Reload the generated environment after Portage adds Guile to PKG_CONFIG_PATH.
source /etc/profile.env
pkg-config --modversion guile-3.0
if [[ $cpv == dev-scheme/guile-git-0.11.0 ]]; then
    emerge --oneshot --nodeps =dev-scheme/bytestructures-2.0.2-r100
fi
if [[ -f /seed/menu.patch ]]; then
    [[ $cpv == dev-scheme/guile-ncurses-3.1-r100 ]]
    install -Dm644 /seed/menu.patch "/etc/portage/patches/$cpv/menu.patch"
fi
bash /seed/capture.sh "$cpv"
