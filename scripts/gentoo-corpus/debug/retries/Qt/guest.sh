#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
if [[ -d /etc/portage/package.use ]]; then
    cp /seed/package.use /etc/portage/package.use/qt-retry
else
    cat /seed/package.use >> /etc/portage/package.use
fi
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
case "$cpv" in
    dev-vcs/svn2git-*) target=svn-all-fast-export; pkg-config --exists Qt6Core5Compat ;;
    media-gfx/clockphoto-*) target=clockphoto; pkg-config --exists Qt6Widgets ;;
    *) exit 1 ;;
esac
bash /seed/capture.sh "$cpv"
# Keep the actual linked ELF alongside the input store, without executing it.
mapfile -t files < <(find "/var/tmp/portage/$cpv/work" -type f -name "$target")
test "${#files[@]}" = 1
cp "${files[0]}" /corpus/final.elf
