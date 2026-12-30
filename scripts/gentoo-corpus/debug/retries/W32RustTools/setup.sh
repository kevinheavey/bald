#!/bin/bash
set -euo pipefail
cd /seed
sha256sum -c inputs.sha256
mkdir -p /var/db/repos/gentoo
tree=gentoo-57dec8dc002a965c647f8d7acd4ffb459e7a31fc
tar -xzf tree.tar.gz --strip-components=1 -C /var/db/repos/gentoo \
    "$tree"/{profiles,eclass,metadata/layout.conf,licenses,app-shells/mcfly,app-text/mdbook,dev-python/minify-html,dev-python/vcsgraph,dev-util/fj-cli,dev-vcs/stgit,media-sound/rescrobbled,sys-apps/cyme,sys-fs/inotify-tools}
bash /seed/configure.sh
for part in rustc rust-std cargo; do
    name=$part-1.99.1-x86_64-unknown-linux-gnu
    tar -xJf "$name.tar.xz" -C /tmp
    bash "/tmp/$name/install.sh" --prefix=/opt/rust-bin-1.99.1 --disable-ldconfig
    rm -rf "/tmp/$name"
done
export PATH=/opt/rust-bin-1.99.1/bin:$PATH
rustc -vV
cargo -V
for wheel in *.whl; do
    python3 -m zipfile -e "$wheel" /usr/lib/python3.14/site-packages
done
install -m755 /usr/lib/python3.14/site-packages/maturin-1.16.0.data/scripts/maturin /usr/local/bin/
tar -xOf dbus.gpkg dbus-1.16.6-5/image.tar.xz |
    tar -xJ --strip-components=1 -C / image/usr/include/dbus-1.0 image/usr/lib64
pkg-config --modversion dbus-1
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
# Only rust_pkg_setup's installed-slot lookup depends on a Rust VDB entry.
rust=/var/db/repos/gentoo/eclass/rust.eclass
echo "ed9a444cafa26a4196eb8e757dd37ec3b3dd55349a8629a4edabb820093bbdb0  $rust" | sha256sum -c -
sed -i 's/_get_rust_slot -b$/export RUST_SLOT=1.99.1 RUST_TYPE=binary/' "$rust"
echo "df4618749b6a48fe98b86e4b65503fd44dccbc35e86d230aa928027173e4da8f  $rust" | sha256sum -c -
