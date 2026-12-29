#!/bin/bash
# Template for /seed/compile.sh in one configured disposable recovery container.
set -euo pipefail
cd /
cpv=$1
[[ $2 == debug && -f /.dockerenv && -d /corpus/records/links ]]
grep -Fxq "$cpv" /seed/packages
recipe=/var/db/repos/gentoo/@EBUILD@
sha256sum -c /seed/checks
flags='@FLAGS@'
printf '\nCOMMON_FLAGS="%s"\nCFLAGS="%s"\nCXXFLAGS="%s"\n' "$flags" "$flags" "$flags" >> /etc/portage/make.conf
if [[ -s /seed/use ]]; then
    if [[ -f /etc/portage/package.use ]]; then
        cat /seed/use >> /etc/portage/package.use
    else
        mkdir -p /etc/portage/package.use
        cp /seed/use /etc/portage/package.use/zz-buildtools
    fi
fi
phase=compile
case "$cpv" in
    app-admin/logsentry-1.1.1-r3)
        phase=install ;;
    games-engines/frotz-2.55-r1)
        install -Dm644 /seed/frotz.patch "/etc/portage/patches/$cpv/buildtools.patch" ;;
    dev-build/libtool-2.5.4)
        # Request the upstream DSO without installing it into the split package.
        cat >> /etc/portage/bashrc <<'HOOK'

if [[ ${CATEGORY}/${PF} == dev-build/libtool-2.5.4 ]]; then
    post_src_compile() {
        emake -C "${S}" libltdl/libltdl.la 'am_libltdl_libltdl_la_rpath=-rpath /usr/lib64'
    }
fi
HOOK
        ;;
esac
cp /seed/retry.json /corpus/
start=$(date +%s%N)
status=0
ebuild "$recipe" clean "$phase" || status=$?
echo "$(( $(date +%s%N) - start ))" > /corpus/build.ns
echo "$status" > /corpus/status
exit "$status"
