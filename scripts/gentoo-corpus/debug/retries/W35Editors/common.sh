#!/bin/bash
# Run inside a disposable build guest, before any target capture.
set -euo pipefail
cd /
test -f /.dockerenv
test -s /etc/portage/gnupg/pubring.kbx
test ! -e /etc/portage/gnupg/pass
test ! -e /etc/portage/gnupg/private-keys-v1.d
install -d -m1777 /tmp /var/tmp
repo=/var/db/repos/gentoo
mkdir -p "$repo"
tar -xzf /seed/tree.tgz -C "$repo" --strip-components=1 -T /seed/tree.list
(cd "$repo" && sha256sum -c /seed/ebuilds.sha256)
chmod -R a+rX /seed "$repo"
bash /seed/configure.sh
cat >>/etc/portage/make.conf <<'CONF'
FEATURES="${FEATURES} -test -binpkg-request-signature"
GENTOO_MIRRORS=""
FETCHCOMMAND="/bin/false"
RESUMECOMMAND="/bin/false"
CONF
# Only these support tools are built from source. Keep the release USE.
emerge --oneshot --nodeps --usepkg=n --getbinpkg=n =dev-python/cython-3.3.1
emerge --oneshot --nodeps --usepkg=n --getbinpkg=n =dev-python/lxml-6.1.3
python3 -c 'from lxml import etree; print("lxml", etree.LXML_VERSION)'
bash /seed/binaries.sh /seed
for tool in glib-mkenums glib-genmarshal glib-compile-schemas glib-compile-resources msgfmt itstool; do
    command -v "$tool"
    "$tool" --version
done
# All five snapshots use gettext and itstool without intltool.
if command -v intltool-update; then echo "unexpected intltool" >&2; exit 1; fi
echo "intltool absent as recorded"
