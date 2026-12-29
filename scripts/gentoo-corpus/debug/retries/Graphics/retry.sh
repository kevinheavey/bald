#!/bin/bash
# IMAGE is a clean import of the public filtered base with the pinned tree.
set -euo pipefail
image=$1
job=$2
test ! -e "$job/raw"
mkdir "$job/attempt"
id=$(docker create --network none --hostname corpus --pids-limit 512 \
    --security-opt=no-new-privileges --memory 8g --cpus 4 "$image" \
    /bin/bash -lc 'sleep 14400')
trap 'docker rm -f "$id" >/dev/null' EXIT
docker cp "$job/seed" "$id:/seed"
docker start "$id" >/dev/null
docker exec -i "$id" /bin/bash -l -s <<'BUILD'
set -eu
cd /
chmod -R a+rX /var/db/repos/gentoo
bash /seed/configure.sh
cpv=$(cat /seed/packages)
if [[ $cpv == media-libs/allegro-4.4.3.1-r1 ]]; then
    install -Dm644 /seed/allegro-pkgconfig.patch "/etc/portage/patches/$cpv/allegro-pkgconfig.patch"
fi
if [[ $cpv == media-libs/urt-3.2_rc1_p20250101 ]]; then
    echo 'MAKEOPTS="-j4 OPTDIRS="' >> /etc/portage/make.conf
fi
for pair in package.use:use package.mask:mask; do
    path=/etc/portage/${pair%:*}
    if ! test -f "$path"; then mkdir -p "$path"; path=$path/graphics; fi
    cat "/seed/${pair#*:}" >> "$path"
done
if test -s /seed/dependencies; then
    options=()
    if [[ $cpv == media-gfx/pdf2svg-0.2.3-r2 ]]; then
        options+=(--exclude dev-lang/python:3.15)
    fi
    emerge "${options[@]}" --onlydeps --autounmask=n --getbinpkg=n --usepkg=n --jobs=2 "=$cpv"
fi
if [[ $cpv == media-gfx/jp2a-1.3.2 ]]; then
    install -Dm644 /seed/jp2a.env /etc/portage/env/graphics-jp2a
    echo "=$cpv graphics-jp2a" > /etc/portage/package.env/graphics-jp2a
fi
bash /seed/capture.sh "$cpv"
BUILD
docker cp "$id:/corpus" "$job/raw"
python3 -B "$(dirname "$0")/audit.py" "$job"
