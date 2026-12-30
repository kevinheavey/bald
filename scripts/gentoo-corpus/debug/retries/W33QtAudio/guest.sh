#!/bin/bash
# Only inside a disposable guest, after copying a single verified seed.
set -euo pipefail
[[ -f /.dockerenv && $0 == /seed/guest.sh ]]
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
if [[ -d /etc/portage/package.use ]]; then
    cp /seed/package.use /etc/portage/package.use/qt-audio
else
    cat /seed/package.use >> /etc/portage/package.use
fi

atoms=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    name=${file#/seed/binpkgs/}
    name=${name%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    [[ -n $prefix && $prefix != */* ]]
    dir=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dir"
    mv "$file" "$dir/$prefix.gpkg.tar"
    atoms+=("=$name")
done
emaint binhost --fix
emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps \
    --usepkgonly --jobs=3 "${atoms[@]}"

# Auxiliary documentation input, separate from the target's distfiles and A.
if [[ $cpv == media-sound/vmpk-0.9.1-r1 ]]; then
    docs=/usr/share/xml/docbook/schema/dtd/4.4
    mkdir -p "$docs"
    unzip -q /seed/docbook-xml-4.4.zip '*.dtd' '*.mod' 'ent/*.ent' -d "$docs"
    test -s "$docs/docbookx.dtd"
fi

# Export the compilation database as independent evidence of flag ordering.
echo 'MYCMAKEARGS="-DCMAKE_EXPORT_COMPILE_COMMANDS=ON"' >> /etc/portage/make.conf
bash /seed/capture.sh "$cpv"
(cd /var/cache/distfiles && sha256sum -c /seed/distfile.sha256)
sha256sum /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd > /corpus/linker.sha256
target=${cpv##*/}
target=${target%%-[0-9]*}
work=/var/tmp/portage/$cpv/work
mapfile -t outputs < <(find "$work" -type f -name "$target")
[[ ${#outputs[@]} == 1 ]]
install -m 0644 "${outputs[0]}" /corpus/final.elf
cp "$work"/*_build/compile_commands.json /corpus/
