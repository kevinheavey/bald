#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
shopt -s nullglob
deps=(/seed/binpkgs/*/*.gpkg.tar)
if (( ${#deps[@]} )); then
    atoms=()
    for file in "${deps[@]}"; do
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
    grep "^CPV:" /var/cache/binpkgs/Packages
    emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "${atoms[@]}"
fi
mkdir -p /etc/portage/package.use
cp /seed/package.use /etc/portage/package.use/desktop
tar -xf /seed/xorgproto-2025.1.tar.xz
cd /xorgproto-2025.1
./configure --prefix=/usr --disable-specs
make install
cd /
bash /seed/capture.sh "$cpv"
case "$cpv" in
    app-editors/*) exe=xvile ;;
    games-arcade/*) exe=gnujump ;;
    games-simulation/*) exe=sim ;;
    x11-wm/*) exe=ratpoison ;;
esac
mapfile -t outputs < <(find "/var/tmp/portage/$cpv/work" -type f -name "$exe" -perm /111)
[[ ${#outputs[@]} == 1 ]]
sha256sum "${outputs[0]}" | cut -d" " -f1 > /corpus/executable.sha256
readelf --debug-dump=info "${outputs[0]}" | grep -A3 DW_AT_producer > /corpus/producers
