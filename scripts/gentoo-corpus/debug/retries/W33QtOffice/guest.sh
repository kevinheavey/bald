#!/bin/bash
# Only inside the disposable pilot guest.
set -euo pipefail
cd /
[[ $(hostname) == corpus && -f /seed/packages && -f /.dockerenv ]]
cpv=$(cat /seed/packages)
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
if [[ -d /etc/portage/package.use ]]; then
    cp /seed/package.use /etc/portage/package.use/qt-office
else
    cat /seed/package.use >> /etc/portage/package.use
fi

atoms=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    name=${file#/seed/binpkgs/}
    name=${name%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    [[ -n $prefix ]]
    dir=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    atoms+=("=$name")
done
emaint binhost --fix
emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps \
    --usepkgonly --jobs=3 "${atoms[@]}"
if [[ $cpv == x11-misc/qps-2.13.0 ]]; then
    mapfile -t support < /seed/support
    emerge --oneshot --nodeps --usepkg=n "${support[@]}"
fi

if [[ $cpv == x11-misc/vym-2.9.568 ]]; then
    echo 'MYCMAKEARGS="-DCMAKE_PROJECT_INCLUDE=/seed/vym.cmake"' >> /etc/portage/make.conf
fi
bash /seed/capture.sh "$cpv"
read -ra archives < /corpus/archives
(cd /var/cache/distfiles && sha256sum -- "${archives[@]}") > /corpus/archives.sha256
mkdir /corpus/final
while read -r output; do
    mapfile -t files < <(find "/var/tmp/portage/$cpv/work" -type f -name "$output")
    [[ ${#files[@]} == 1 ]]
    install -m644 "${files[0]}" "/corpus/final/$output"
done < /seed/outputs
