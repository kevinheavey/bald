#!/bin/bash
# Inside the disposable guest only.
set -euo pipefail
[[ -f /.dockerenv && $(hostname) == corpus ]]
cd /
cpv=$(cat /seed/packages)
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
# Dependency preparation is outside the target capture.
mv /etc/corpus/mode /etc/corpus/disabled
mkdir -p /etc/portage/package.use
cp /seed/package.use /etc/portage/package.use/widgets
cat >>/etc/portage/make.conf <<'EOF'
FETCHCOMMAND="/bin/false"
RESUMECOMMAND="/bin/false"
EOF

early=()
libs=()
gtk=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    name=${file#/seed/binpkgs/}
    name=${name%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    [[ -n $prefix && $prefix != */* ]]
    dir=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    case "$name" in
        x11-libs/gtk+-*|gui-libs/gtk-*) gtk+=("=$name") ;;
        dev-libs/glib-*|x11-misc/shared-mime-info-*|dev-util/glib-utils-*|acct-*/*|app-eselect/*)
            early+=("=$name") ;;
        *) libs+=("=$name") ;;
    esac
done
emaint binhost --fix
install_bins() {
    emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "$@"
}
install_bins "${early[@]}"
install_bins "${libs[@]}"
pkg-config --modversion pango cairo pangocairo shared-mime-info
test -s /usr/share/mime/mime.cache
glib-mkenums --version
glib-genmarshal --version
[[ ${#gtk[@]} == 1 ]]
install_bins "${gtk[@]}"

case "$cpv" in
    dev-libs/gdl-3.40.0-r2)
        intltool-update --version
        perl -MXML::Parser -e 1
        pkg-config --modversion gtk+-3.0 gobject-introspection-1.0 ;;
    dev-libs/libmateweather-1.28.2)
        # The public binhost has moved on. Build both tools with the pinned ebuilds.
        for dep in dev-python/cython-3.3.1 dev-python/lxml-6.1.3; do
            emerge --oneshot --nodeps --usepkg=n --getbinpkg=n "=$dep"
        done
        itstool --version
        pkg-config --modversion gtk+-3.0 libsoup-3.0 ;;
    dev-libs/libtimezonemap-0.4.6_p7)
        # Upstream "make all" would actually run test-timezone. Leave the
        # noinst_PROGRAMS link intact but remove the edge to check-local.
        patchdir=/etc/portage/patches/$cpv
        mkdir -p "$patchdir"
        cat >"$patchdir/compile-only.patch" <<'PATCH'
--- a/src/Makefile.am
+++ b/src/Makefile.am
@@ -68 +68 @@
-all-local: check-local
+all-local:
PATCH
        # Fail before make if a Portage patch was skipped.
        cat >>/etc/portage/bashrc <<'EOF'
if [[ ${EBUILD_PHASE:-} == compile ]]; then
    grep -Fxq 'all-local:' "$S/src/Makefile.am" || die "missing compile-only patch"
    grep -Fxq 'all-local:' "$S/src/Makefile" || die "unsafe generated Makefile"
fi
EOF
        pkg-config --modversion gtk+-3.0 libsoup-3.0 json-glib-1.0 gobject-introspection-1.0 ;;
    dev-libs/granite-7.7.0|dev-libs/libgnome-games-support-2.0.2)
        pkg-config --modversion gtk4 gee-0.8
        valac-0.56 --version
        if [[ $cpv == dev-libs/granite-* ]]; then sassc --version; fi ;;
    *) exit 2 ;;
esac
# Save non-executable originals before g-ir-scanner can delete its private
# helper. The pinned capture module still runs the linker and records the hash.
# Keep /usr/lib/corpus/ld-capture importable by the pilot's collect.py.
cat >/usr/lib/corpus/keep-original <<'PY'
#!/usr/bin/python3 -I
import os
from pathlib import Path
import runpy
import shutil
import sys

capture = runpy.run_path("/usr/lib/corpus/ld-capture")
rc = capture["main"]()
if not rc and os.environ.get("EBUILD_PHASE") == "compile":
    args = capture["expand_args"](sys.argv[1:], os.getcwd())
    output = Path(capture["output_path"](args)).resolve()
    work = Path("/var/tmp/portage", os.environ["CATEGORY"], os.environ["PF"], "work")
    if output.is_file() and output.is_relative_to(work):
        originals = Path("/corpus/originals")
        originals.mkdir(exist_ok=True)
        with output.open("rb") as src, (originals / output.name).open("xb") as dst:
            shutil.copyfileobj(src, dst)
sys.exit(rc)
PY
chmod 755 /usr/lib/corpus/keep-original
for dir in /usr/libexec/gcc/x86_64-pc-linux-gnu/16 /usr/local/bin; do
    for tool in ld ld.bfd x86_64-pc-linux-gnu-ld; do
        [[ $(readlink "$dir/$tool") == /usr/lib/corpus/ld-capture ]]
        ln -sf /usr/lib/corpus/keep-original "$dir/$tool"
    done
done
mv /etc/corpus/disabled /etc/corpus/mode
bash /seed/capture.sh "$cpv"
# Record the actual distfiles in the guest selected by the compile-phase A.
python3 - <<'PY'
import hashlib
import json
from pathlib import Path

dist = Path("/var/cache/distfiles")
hashes = {}
for name in Path("/corpus/archives").read_text().split():
    if name != Path(name).name or name in hashes:
        raise ValueError(f"invalid A entry {name}")
    with (dist / name).open("rb") as src:
        hashes[name] = hashlib.file_digest(src, "sha256").hexdigest()
Path("/corpus/archive_sha256.json").write_text(json.dumps(hashes, sort_keys=True))
PY
