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
case "$cpv" in
    games-*)
        sdl-config --version
        pkg-config --exists sdl2
        if [[ $cpv == games-puzzle/mures-* ]]; then
            pkg-config --exists SDL_image SDL_net SDL_ttf
        fi ;;
    media-sound/brutefir-*) pkg-config --exists fftw3 fftw3f alsa jack ;;
    media-sound/gom-*) pkg-config --exists ncurses ;;
esac
bash /seed/capture.sh "$cpv"
