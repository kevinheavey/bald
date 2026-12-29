#!/bin/bash
# Run only in the disposable offline container.
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
atoms=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    cpv=${file#/seed/binpkgs/}
    cpv=${cpv%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    test -n "$prefix"
    dir=/var/cache/binpkgs/${cpv%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    atoms+=("=$cpv")
done
emaint binhost --fix
emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "${atoms[@]}"
if [[ $(cat /seed/packages) == app-text/wv2-0.4.2-r4 ]]; then
    install -Dm644 /seed/wv2-cmake4.patch /etc/portage/patches/app-text/wv2-0.4.2-r4/wv2-cmake4.patch
fi
bash /seed/capture.sh "$(cat /seed/packages)"
