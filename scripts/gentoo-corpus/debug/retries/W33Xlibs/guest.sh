#!/bin/bash
# Only run inside the disposable, offline Gentoo root.
set -euo pipefail
test -f /.dockerenv
cd /
cpv=$(cat /seed/packages)
mkdir -p /var/db/repos
mv /tree /var/db/repos/gentoo
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
if [[ -s /seed/package.use ]]; then
    install -Dm644 /seed/package.use /etc/portage/package.use/w33xlibs
fi

# No published binary for the development headers. Use the pinned ebuild.
emerge --oneshot --nodeps --usepkg=n =x11-base/xorg-proto-2025.1
atoms=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    dep=${file#/seed/binpkgs/}
    dep=${dep%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    test -n "$prefix"
    dir=/var/cache/binpkgs/${dep%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    atoms+=("=$dep")
done
emaint binhost --fix
emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "${atoms[@]}"

if [[ -f /seed/target.env ]]; then
    install -Dm644 /seed/target.env /etc/portage/env/w33xlibs
    mkdir -p /etc/portage/package.env
    printf '=%s w33xlibs\n' "$cpv" > /etc/portage/package.env/w33xlibs
fi
case "$cpv" in
    app-editors/nedit-5.8)
        install -Dm644 /seed/nedit-no-run.patch "/etc/portage/patches/$cpv/no-run.patch"
        cat >>/etc/portage/bashrc <<'EOF'
pre_src_compile() {
    if grep -Fq 'source/nedit -V' Makefile; then die "nedit version command remains"; fi
}
EOF
        ;;
    x11-libs/fox-1.7.85)
        # The tarball contains icons.h and icons.cpp. Never run the packaged utility.
        cat >>/etc/portage/bashrc <<'EOF'
if [[ ${EBUILD_PHASE:-} == compile ]]; then export MAKEFLAGS='RESWRAP=/bin/false'; fi
EOF
        ;;
esac
bash /seed/capture.sh "$cpv"
