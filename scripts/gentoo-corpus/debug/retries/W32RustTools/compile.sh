#!/bin/bash
set -euo pipefail
cpv=$1
test "$2" = debug
cat >> /etc/portage/make.conf <<'CONF'
COMMON_FLAGS="-O0 -g -pipe"
CFLAGS="-O0 -g -pipe"
CXXFLAGS="-O0 -g -pipe"
RUSTFLAGS="-C opt-level=0 -C debuginfo=2 -C strip=none -C linker-features=-lld -C link-arg=-fuse-ld=bfd"
CONF
cat >> /etc/portage/bashrc <<'CONF'
export CARGO_NET_OFFLINE=true CARGO_PROFILE_RELEASE_OPT_LEVEL=0
export CARGO_PROFILE_RELEASE_DEBUG=2 CARGO_PROFILE_RELEASE_STRIP=none
export CARGO_PROFILE_RELEASE_LTO=false RUSTC_WRAPPER=/seed/rustc-wrapper
if [[ ${CATEGORY}/${PF} == dev-vcs/stgit-2.6.1 ]]; then
    # Upstream completion generation runs the new stg executable.
    pre_src_compile() { src_compile() { cargo_src_compile; }; }
fi
CONF
cat /seed/switches >> /etc/portage/package.use/w32
cp -r /seed/tree/. /var/db/repos/gentoo/
sha256sum -c /seed/tree.sha256
start=$(date +%s%N)
status=0
ebuild "/var/db/repos/gentoo/$(cat /seed/recipe)" clean compile || status=$?
echo "$(( $(date +%s%N)-start ))" > /corpus/build.ns
echo "$status" > /corpus/status
exit "$status"
