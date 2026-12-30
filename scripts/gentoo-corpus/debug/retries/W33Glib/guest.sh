#!/bin/bash
# Only the disposable worker may install the build dependencies.
set -euo pipefail
[[ -f /.dockerenv && $0 == /seed/guest.sh ]]
cd /
mkdir -p /var/db/repos
mv /tree /var/db/repos/gentoo
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
cat >>/etc/portage/make.conf <<'CONF'
FETCHCOMMAND="/bin/false"
RESUMECOMMAND="/bin/false"
PORTAGE_BINHOST=""
CONF

# Keep any compiler probes of the build tools out of the target capture.
mkdir -p /corpus/{hcache,store,records/{tmp,links}}
chmod -R 1777 /corpus
if [[ -s /seed/accounts ]]; then
    mapfile -t accounts </seed/accounts
    emerge --oneshot --nodeps "${accounts[@]/#/=}"
fi
atoms=()
while read -r dep; do
    file=/seed/binpkgs/$dep.gpkg.tar
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    [[ $prefix == "${dep#*/}"-[0-9]* ]]
    dir=${dep%%-[0-9]*}
    install -Dm644 "$file" "/var/cache/binpkgs/$dir/$prefix.gpkg.tar"
    atoms+=("=$dep")
done </seed/binaries
emaint binhost --fix
emerge --oneshot --nodeps --usepkgonly --binpkg-changed-deps=n --binpkg-respect-use=n "${atoms[@]}"

while read -r tool; do
    # Only gtk-doc's own translated manual needs itstool.
    if [[ $tool == dev-util/gtk-doc-1.36.1 ]]; then
        MYMESONARGS=-Dyelp_manual=false emerge --oneshot --nodeps "=$tool"
    else
        emerge --oneshot --nodeps "=$tool"
    fi
done </seed/tools
cpv=$(cat /seed/packages)
if [[ $cpv == dev-libs/libgee-0.20.8 ]]; then
    # assemblyinfo.c contains only pragmas. Retain macro DWARF for this empty unit.
    echo "=$cpv w33-gee" >/etc/portage/package.env/w33-gee
    echo 'CFLAGS="${CFLAGS} -g3"' >/etc/portage/env/w33-gee
fi
bash /seed/capture.sh "$cpv"
cd /var/cache/distfiles
sha256sum -c /seed/target.sha256
sha256sum -- "$(head -1 /corpus/archives)" >/corpus/target.sha256
