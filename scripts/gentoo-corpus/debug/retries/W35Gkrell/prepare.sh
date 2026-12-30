#!/bin/bash
# Inside a new offline guest. Only the tool and library layer is shared.
set -euo pipefail
cd /

binaries() {
    emerge --nodeps --oneshot --usepkgonly --binpkg-changed-deps=n \
        --binpkg-respect-use=n --quiet-build=n "$@"
}

sources() {
    emerge --nodeps --oneshot --usepkg=n --getbinpkg=n --quiet-build=n "$@"
}

bootstrap() {
    mkdir -p /var/db/repos/gentoo /etc/portage/package.use
    python3 -I - <<'PY'
import hashlib, json, re, subprocess, tarfile
from pathlib import Path

seed = Path("/seed")
repo = Path("/var/db/repos/gentoo")
plan = json.loads((seed / "inputs.json").read_bytes())
dirs = {"profiles", "licenses", "eclass", "metadata/layout.conf"}
for name in [*plan["binaries"], *plan["archives"]]:
    dirs.add(re.split(r"-[0-9]", name, maxsplit=1)[0])
with tarfile.open(seed / "tree.tgz") as tar:
    prefix = tar.next().name.rstrip("/") + "/"
subprocess.run(["tar", "-xzf", seed / "tree.tgz", "-C", repo, "--strip-components=1",
                *(prefix + d for d in sorted(dirs))], check=True)

def check(path, expected):
    with path.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != expected:
            raise ValueError(path)

for spec in plan["archives"].values():
    check(seed / "distfiles" / spec["file"], spec["sha256"])
    if "ebuild" in spec:
        check(repo / spec["ebuild"], spec["ebuild_sha256"])
for name, spec in plan["binaries"].items():
    path = seed / "binpkgs" / (name + ".gpkg.tar")
    check(path, spec["sha256"])
    with tarfile.open(path) as tar:
        first = tar.next().name
    folder = Path("/var/cache/binpkgs") / re.split(r"-[0-9]", name, maxsplit=1)[0]
    folder.mkdir(parents=True, exist_ok=True)
    path.rename(folder / (first.split("/")[0] + ".gpkg.tar"))
with (seed / "common").open("w") as f:
    for name in plan["common"]:
        if not name.startswith(("dev-libs/glib-", "x11-libs/gtk+-", "x11-libs/pango-",
                                "x11-libs/cairo-", "x11-libs/gdk-pixbuf-")):
            print("=" + name, file=f)
PY
    chmod -R a+rX /var/db/repos/gentoo /seed
    cp /seed/package.use /etc/portage/package.use/gkrellm
    bash /seed/configure.sh
    emaint binhost --fix
}

tools() {
    sources =x11-base/xorg-proto-2025.1 =dev-perl/Devel-CheckLib-1.160.0-r1 \
        =dev-perl/XML-Parser-2.470.0-r1 =dev-util/intltool-0.51.0-r3 \
        =dev-python/docutils-0.23 =dev-util/glib-utils-2.88.4
    for tool in glib-genmarshal glib-mkenums intltoolize intltool-merge; do
        command -v "$tool"
    done
    # itstool is absent from all six installed snapshots.
    if command -v itstool; then echo 'Unexpected itstool' >&2; exit 1; fi
}

desktop() {
    binaries =dev-libs/glib-2.88.4-r1
    sources =x11-misc/shared-mime-info-2.5.1
    mapfile -t atoms < /seed/common
    binaries "${atoms[@]}"
    binaries =x11-libs/cairo-1.18.4-r1
    binaries =x11-libs/pango-1.58.2 =x11-libs/gdk-pixbuf-2.44.8
    pkg-config --exists cairo pangocairo pango gdk-pixbuf-2.0 shared-mime-info
    test -s /usr/share/mime/mime.cache
    binaries =x11-libs/gtk+-2.24.33-r4
    pkg-config --exists gtk+-2.0
    sources =app-admin/gkrellm-2.5.1
    pkg-config --modversion gkrellm
    test -s /usr/include/gkrellm2/gkrellm.h
}

bootstrap
tools
desktop
