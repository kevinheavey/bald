#!/bin/bash
# Run only inside the fresh worker.
set -euo pipefail
cd /
cpv=$(cat /seed/packages)
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
if [[ -d /etc/portage/package.use ]]; then
    cp /seed/package.use /etc/portage/package.use/w33window
else
    cat /seed/package.use >> /etc/portage/package.use
fi

# The runtime index doesn't include the protocol headers.
emerge --oneshot --nodeps =x11-base/xorg-proto-2025.1
atoms=()
last=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    dep=${file#/seed/binpkgs/}
    dep=${dep%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    test -n "$prefix"
    dir=/var/cache/binpkgs/${dep%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    # GTK's input module cache needs the other libraries at post-install.
    case "$dep" in
        x11-libs/gtk+-*) last+=("=$dep") ;;
        *) atoms+=("=$dep") ;;
    esac
done
emaint binhost --fix
emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly \
    "${atoms[@]}" "${last[@]}"

if (( ${#last[@]} )); then
    emerge --oneshot --nodeps =x11-misc/shared-mime-info-2.5.1
    pkg-config --modversion gtk+-3.0 shared-mime-info gl egl
fi
# The PCRE and WRASTER configure macros each append -L/usr/lib (32-bit).
# Restore the profile LDFLAGS at make time. Keep wall-clock timestamps
# out of both the archive members and the symbol index.
cat >> /etc/portage/bashrc <<'SH'
if [[ ${CATEGORY:-}/${PF:-} == x11-plugins/wmweather+-2.18-r1 && ${EBUILD_PHASE:-} == compile ]]; then
    export MAKEFLAGS="LDFLAGS=${LDFLAGS// /\\ } ARFLAGS=crD RANLIB=${CHOST}-ranlib\\ -D"
fi
SH
bash /seed/capture.sh "$cpv"
python3 -B /seed/verify.py
