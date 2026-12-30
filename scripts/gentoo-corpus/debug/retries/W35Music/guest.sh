#!/bin/bash
# Runs only inside the build guest. No upstream tests or target installation.
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
cp /seed/package.use /etc/portage/package.use/music

# Portage --nodeps does not promise to order post-install prerequisites.
# Keep shared-mime-info after GLib, and GTK after its entire graphics stack.
early=() mime=() pixbuf=() icons=() gtk=() wrappers=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    name=${file#/seed/binpkgs/}
    name=${name%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    [[ $prefix == "${name#*/}-"* ]]
    dir=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    case "$name" in
        x11-misc/shared-mime-info-*) mime+=("=$name") ;;
        x11-libs/gdk-pixbuf-*) pixbuf+=("=$name") ;;
        dev-util/gtk-update-icon-cache-*) icons+=("=$name") ;;
        x11-libs/gtk+-*) gtk+=("=$name") ;;
        dev-cpp/*|x11-libs/libnotify-*) wrappers+=("=$name") ;;
        *) early+=("=$name") ;;
    esac
done
emaint binhost --fix
install_binaries() {
    if (( $# )); then
        emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "$@"
    fi
}
install_binaries "${early[@]}"
command -v glib-genmarshal
command -v glib-mkenums
if ! command -v itstool; then echo "itstool absent (not requested by the pinned builds)"; fi
if (( ${#gtk[@]} )); then
    for tool in intltool-update intltool-merge intltool-extract; do command -v "$tool"; done
    perl -MXML::Parser -e 1
    install_binaries "${mime[@]}"
    install_binaries "${pixbuf[@]}"
    install_binaries "${icons[@]}"
    pkg-config --modversion pango cairo shared-mime-info
    test -s /usr/share/mime/mime.cache
    install_binaries "${gtk[@]}"
    install_binaries "${wrappers[@]}"
fi

# Two original build GPKGs are absent. Rebuild those exact ebuilds with
# their release USE in this guest before enabling debug target capture.
dep=$(python3 -c 'import json; print(*json.load(open("/seed/plan.json"))["rebuild"])')
if [[ -n $dep ]]; then
    install -d -o portage -g portage /corpus
    cat >> /etc/portage/bashrc <<'SH'
if [[ ${EBUILD_PHASE:-} == compile && ${CATEGORY:-}/${PF:-} == "$(cat /seed/source-dep)" ]]; then
    printf '%s\n' "$A" > /corpus/dependency-A
fi
SH
    echo "$dep" > /seed/source-dep
    emerge --oneshot --nodeps --usepkg=n --getbinpkg=n --quiet-build=n "=$dep"
    test -s /corpus/dependency-A
    mv /corpus /dependency-log
fi

case "$cpv" in
    media-sound/grip-*) pkg-config --modversion gtk+-2.0 cdparanoia-3 libcurl ;;
    media-sound/lxmusic-*) pkg-config --modversion gtk+-3.0 xmms2-client xmms2-client-glib libnotify ;;
    media-sound/qsampler-*) pkg-config --modversion Qt6Widgets Qt6Svg gig lscp alsa ;;
    media-sound/ripperx-*) pkg-config --modversion gtk+-2.0 taglib ;;
    media-sound/seq24-*)
        pkg-config --modversion gtkmm-2.4 alsa
        # Only forward declarations survive the __WIN32__ guards on Linux.
        # Keep this object and ask GCC for macro debug info in this unit alone.
        echo 'src/midibus_portmidi.o: override CXXFLAGS += -g3' > /seed/seq24.mk
        cat >> /etc/portage/bashrc <<'SH'
if [[ ${CATEGORY:-}/${PF:-} == media-sound/seq24-0.9.3-r1 && ${EBUILD_PHASE:-} == compile ]]; then
    export MAKEFILES=/seed/seq24.mk
fi
SH
        ;;
esac

bash /seed/capture.sh "$cpv"
if [[ -n $dep ]]; then cp /dependency-log/dependency-A /corpus/; fi
python3 - <<'PY'
import json
from pathlib import Path
import shutil
plan = json.loads(Path("/seed/plan.json").read_text())
dest = Path("/corpus/final")
dest.mkdir()
work = Path("/var/tmp/portage", plan["cpv"], "work")
for name in plan["outputs"]:
    result, = [f for f in work.rglob(name) if f.is_file() and not f.is_symlink() and f.stat().st_mode & 0o111]
    shutil.copyfile(result, dest / name)
PY
