#!/bin/bash
set -eu
cd /
test -d /var/db/pkg/sys-libs/glibc-2.43-r7
test -x /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd
mkdir -p /usr/lib/corpus /etc/corpus /etc/sandbox.d /var/cache/distfiles /var/tmp /var/log
cp /seed/distfiles/* /var/cache/distfiles/
chown portage:portage /var/cache/distfiles
chmod 2775 /var/cache/distfiles
chmod 644 /var/cache/distfiles/*
install -m755 /seed/ld-capture.py /usr/lib/corpus/ld-capture
for d in /usr/libexec/gcc/x86_64-pc-linux-gnu/16 /usr/local/bin; do
 for t in ld ld.bfd x86_64-pc-linux-gnu-ld; do ln -sf /usr/lib/corpus/ld-capture "$d/$t"; done
done
echo 'SANDBOX_WRITE="/corpus/"' > /etc/sandbox.d/90corpus
echo bfd > /etc/corpus/mode
cat >> /etc/portage/make.conf <<'CONF'

MAKEOPTS="-j4"
FEATURES="-getbinpkg -buildpkg -news -pid-sandbox -network-sandbox -ipc-sandbox -mount-sandbox -xattr -parallel-fetch -test"
ACCEPT_LICENSE="-* @FREE"
ACCEPT_KEYWORDS="amd64 ~amd64"
CONF
gcc --version | head -1
ld.bfd --version | head -1
readlink -f /etc/portage/make.profile
test "$(readlink -f /etc/portage/make.profile)" = /var/db/repos/gentoo/profiles/default/linux/amd64/23.0
test "$(cat /var/db/pkg/sys-libs/glibc-2.43-r7/BINPKGMD5)" = 0cf944c47e4104056e1593e32cb22fbe
