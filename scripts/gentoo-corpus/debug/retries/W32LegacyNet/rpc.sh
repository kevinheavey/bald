cat >>/etc/portage/make.conf <<'CONF'
FEATURES="-getbinpkg -buildpkg -news -pid-sandbox -network-sandbox -ipc-sandbox -mount-sandbox -xattr -parallel-fetch"
MAKEOPTS="-j4"
CONF
ebuild /var/db/repos/gentoo/net-libs/rpcsvc-proto/rpcsvc-proto-1.4.4-r1.ebuild clean compile
install -m755 /var/tmp/portage/net-libs/rpcsvc-proto-1.4.4-r1/work/rpcsvc-proto-1.4.4/rpcgen/rpcgen /usr/local/bin/rpcgen
