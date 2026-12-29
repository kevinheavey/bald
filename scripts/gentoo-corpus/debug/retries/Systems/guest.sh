#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
shopt -s nullglob
deps=(/seed/binpkgs/*/*.gpkg.tar)
if (( ${#deps[@]} )); then
    atoms=()
    for file in "${deps[@]}"; do
        name=${file#/seed/binpkgs/}
        name=${name%.gpkg.tar}
        prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
        test -n "$prefix"
        dir=/var/cache/binpkgs/${name%%-[0-9]*}
        mkdir -p "$dir"
        cp "$file" "$dir/$prefix.gpkg.tar"
        atoms+=("=$name")
    done
    emaint binhost --fix
    grep "^CPV:" /var/cache/binpkgs/Packages
    emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "${atoms[@]}"
fi
if [[ $cpv == app-admin/cronlocker-0.5.0 ]]; then
    tar -C /opt -xf /seed/go.tar.gz
    cat >>/etc/portage/bashrc <<'HOOK'
if [[ ${PF:-} == cronlocker-0.5.0 ]]; then
    export PATH="/opt/go/bin:$PATH" GOROOT=/opt/go GOTOOLCHAIN=local GOPROXY=off
    export GOFLAGS='-x -v -modcacherw -buildvcs=false -buildmode=pie -mod=vendor "-gcflags=all=-N -l" -ldflags=-linkmode=external'
    export CGO_ENABLED=1 CGO_CFLAGS="-O0 -g -pipe -grecord-gcc-switches" GOMAXPROCS=4
fi
HOOK
fi
if [[ $cpv == app-admin/lsyncd-2.3.1 ]]; then
    echo 'LUA_SINGLE_TARGET="lua5-3"' >> /etc/portage/make.conf
fi
bash /seed/capture.sh "$cpv"
