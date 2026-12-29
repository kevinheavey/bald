#!/bin/bash
# Inside a fresh offline container only. No target install, tests or startup.
set -euo pipefail
test -f /.dockerenv
cd /seed
sha256sum --strict -c inputs.sha256
cpv=$(cat packages)
repo=/var/db/repos/gentoo
mkdir -p "$repo"
tar -xzf tree.tgz -C "$repo" --strip-components=1 --wildcards \
    '*/profiles/*' '*/eclass/*' '*/metadata/layout.conf' '*/licenses/*' \
    '*/x11-base/xorg-proto/*' '*/x11-misc/shared-mime-info/*' \
    '*/dev-libs/gobject-introspection-common/*' '*/dev-util/glib-utils/*' \
    "*/${cpv%-[0-9]*}/*"
chmod -R a+rX "$repo" /seed
install -m644 package.use /etc/portage/package.use/widgets
bash configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -

# Populate Portage's VDB for the verified binary subset, without resolving
# or fetching any other packages.
atoms=()
for file in gpkg/*/*.tar; do
    dep=${file#gpkg/}
    dep=${dep%.tar}
    prefix=$(tar -tf "$file" | sed -n '1s@/gpkg-1$@@p')
    test -n "$prefix"
    dir=/var/cache/binpkgs/${dep%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    if [[ $dep != x11-libs/gtk+-3.24.52 ]]; then atoms+=("=$dep"); fi
done
emaint binhost --fix
# GTK's postinst runs gtk-query-immodules, which already needs Pango and X.
opts=(--oneshot --nodeps --usepkgonly --getbinpkg=n --jobs=2
      --binpkg-changed-deps=n --binpkg-respect-use=n)
emerge "${opts[@]}" "${atoms[@]}"
emerge "${opts[@]}" =x11-libs/gtk+-3.24.52

# These build inputs are absent from the runtime layer.
for dep in x11-base/xorg-proto-2025.1 dev-libs/gobject-introspection-common-1.86.0; do
    ebuild "$repo/${dep%-*}/${dep#*/}.ebuild" clean install
    cp -a "/var/tmp/portage/$dep/image/." /
done
# GdkPixbuf and Viewnior require only the generated pkg-config file.
mime=shared-mime-info-2.5.1
ebuild "$repo/x11-misc/shared-mime-info/$mime.ebuild" clean configure
install -m644 "/var/tmp/portage/x11-misc/$mime/work/$mime-build/shared-mime-info.pc" /usr/share/pkgconfig/
# Follow glib-utils' generator substitutions, omitting the unrelated manpages.
ebuild "$repo/dev-util/glib-utils/glib-utils-2.88.4.ebuild" clean unpack
for tool in glib-genmarshal glib-mkenums; do
    sed 's:@VERSION@:2.88.4:g;s:@PYTHON@:/usr/bin/python3.14:g' \
        "/var/tmp/portage/dev-util/glib-utils-2.88.4/work/glib-2.88.4/gobject/$tool.in" > "/usr/bin/$tool"
    chmod 755 "/usr/bin/$tool"
done
pkg-config --print-errors --cflags gtk+-3.0
bash /seed/capture.sh "$cpv"
cd /var/cache/distfiles
read -r archive < /corpus/archives
sha256sum -- "$archive" > /corpus/archive.sha256
# Retain the main linked file for comparison to the recorded hash and DWARF.
mapfile -t outputs < <(find "/var/tmp/portage/$cpv/work" -type f -name "$(cat /seed/primary)")
test "${#outputs[@]}" = 1
install -m644 "${outputs[0]}" /corpus/final.elf
