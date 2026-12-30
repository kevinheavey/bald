#!/bin/bash
# Only run inside the disposable Gentoo worker.
set -euo pipefail
[[ -f /.dockerenv && -f /seed/configure.sh && -d /var/db/repos/gentoo ]] || {
    echo 'Use run.sh to create the offline Gentoo guest.' >&2
    exit 1
}
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
bash /seed/configure.sh

if [[ -f /seed/helpers.json ]]; then
    # No runtime objects for these historical build-tool variants. Build once
    # from the pinned distfiles, with the base's normal flags, before capture.
    for name in dev-python/cython-3.3.1 dev-python/lxml-6.1.3; do
        emerge --oneshot --nodeps --usepkg=n --buildpkg=y --quiet-build=n "=$name"
    done
    python3 - <<'PY'
import json
from pathlib import Path
for cpv, expected in json.loads(Path("/seed/helpers.json").read_bytes()).items():
    vdb = Path("/var/db/pkg") / cpv
    for field in ("SLOT", "USE"):
        actual = (vdb / field).read_text()
        if sorted(actual.split()) != sorted(expected[field].split()):
            raise ValueError(f"{cpv}: {field} mismatch")
    print(cpv, expected["USE"])
PY
    python3 -c 'from lxml import etree; print(etree.LXML_VERSION)'
    exit 0
fi

cpv=$(cat /seed/packages)
use=/etc/portage/package.use
if [[ -d $use ]]; then use=$use/w35puzzle; fi
cat /seed/package.use >> "$use"
core=() mime=() graphics=() gtk=() last=()
cp -R /seed/binpkgs/. /var/cache/binpkgs/
while read -r name; do
    case "$name" in
        x11-misc/shared-mime-info-*) mime+=("=$name") ;;
        x11-libs/gtk+-*) gtk+=("=$name") ;;
        dev-libs/libgnome-games-support-*|dev-lang/vala-*|dev-libs/appstream-glib-*) last+=("=$name") ;;
        x11-libs/gdk-pixbuf-*|dev-util/gtk-update-icon-cache-*|gnome-base/librsvg-*) graphics+=("=$name") ;;
        *) core+=("=$name") ;;
    esac
done < /seed/dependencies
if [[ -d /var/cache/binpkgs/dev-python ]]; then
    core+=(=dev-python/cython-3.3.1 =dev-python/lxml-6.1.3)
fi
emaint binhost --fix
install_group() {
    (( $# > 0 ))
    emerge --oneshot --nodeps --usepkgonly --binpkg-respect-use=n --binpkg-changed-deps=n "$@"
}
install_group "${core[@]}"
install_group "${mime[@]}"
install_group "${graphics[@]}"
echo 'Checking Cairo, Pango and shared-mime-info before GTK'
pkg-config --modversion cairo pango shared-mime-info
test -s /usr/share/mime/mime.cache
install_group "${gtk[@]}"
install_group "${last[@]}"

glib-genmarshal --version
glib-mkenums --version
glib-compile-resources --version
glib-compile-schemas --version
intltool-update --version
perl -MXML::Parser -e 'print "$XML::Parser::VERSION\n"'
if [[ $cpv == games-puzzle/gweled-0.9.1-r3 ]]; then
    pkg-config --modversion gtk+-2.0 librsvg-2.0 libmikmod
    # At -O0 sge_core.o references rint. Put libm after the objects via
    # Autoconf's LIBS, preserving configure's own -export-dynamic.
    cat >> /etc/portage/bashrc <<'SH'
if [[ ${CATEGORY:-}/${PF:-} == games-puzzle/gweled-0.9.1-r3 && ${EBUILD_PHASE:-} == configure ]]; then
    export LIBS=-lm
fi
SH
else
    itstool --version
    valac-0.56 --version
    pkg-config --modversion gtk+-3.0 librsvg-2.0 gsound
fi
bash /seed/capture.sh "$cpv"

# Save non-executable reference bytes outside the store for an independent
# comparison. No test or application is launched.
python3 -I - "$cpv" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

corpus = Path("/corpus")
work = Path("/var/tmp/portage") / sys.argv[1] / "work"
refs = corpus / "references"
refs.mkdir()
for path in (corpus / "records/links-bfd").glob("*.json"):
    record = json.loads(path.read_bytes())
    if record["exit"] or record["env"].get("EBUILD_PHASE") != "compile":
        continue
    output = (Path(record["cwd"]) / record["output"]).resolve(strict=True)
    if not output.is_relative_to(work):
        raise ValueError(f"unexpected output {output}")
    (refs / path.stem).write_bytes(output.read_bytes())
names = json.loads((corpus / "effective.json").read_bytes())["A"].split()
hashes = {}
for name in names:
    if Path(name).name != name:
        raise ValueError("invalid A")
    with (Path("/var/cache/distfiles") / name).open("rb") as f:
        hashes[name] = hashlib.file_digest(f, "sha256").hexdigest()
(corpus / "distfiles.json").write_text(json.dumps(hashes))
PY
