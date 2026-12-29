set -euo pipefail
mkdir -p /var/db/repos/gentoo
tar xzf /seed/tree.tgz -C /var/db/repos/gentoo --strip-components=1 --wildcards '*/profiles/*' '*/eclass/*' '*/metadata/layout.conf' '*/licenses/*' '*/x11-apps/*' '*/x11-base/*' '*/x11-misc/*' '*/x11-plugins/*' '*/x11-wm/*'
chmod -R a+rX /var/db/repos/gentoo
bash /seed/configure.sh
for cpv in x11-base/xorg-proto-2025.1 x11-misc/xorg-cf-files-1.0.9 x11-misc/imake-1.0.10; do
 ebuild "/var/db/repos/gentoo/${cpv%-*}/${cpv#*/}.ebuild" clean install
 cp -a "/var/tmp/portage/$cpv/image/." /
done
for f in /seed/*.gpkg; do
 member=$(tar tf "$f" | grep -E "/image\.tar\.(xz|zst)$")
 decompress=xz
 [[ $member == *.zst ]] && decompress=zstd
 tar -xOf "$f" "$member" | "$decompress" -dc | tar -xf - --strip-components=1 --keep-directory-symlink -C /
done
ldconfig
ebuild /var/db/repos/gentoo/x11-apps/xmessage/xmessage-1.0.7.ebuild clean install
cp -a /var/tmp/portage/x11-apps/xmessage-1.0.7/image/. /
mkdir -p /etc/portage/patches/x11-misc/stalonetray-1.5.0
install -m644 /seed/stalonetray.patch /etc/portage/patches/x11-misc/stalonetray-1.5.0/
cat /seed/overrides >> /etc/portage/bashrc
test "$(readlink -f /usr/lib64/libresolv.so)" = /usr/lib64/libresolv.so.2
ln -sfn libresolv.so.2 /usr/lib64/libresolv.so
