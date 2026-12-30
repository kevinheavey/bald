#!/bin/bash
# Run in a fresh copy of the common image for this CPV.
set -euo pipefail
cd /
cpv=$1
grep -Fxq "$cpv" /seed/packages
case "$cpv" in
    x11-plugins/gkrellaclock-0.3.4-r2|x11-plugins/gkrellfire-0.4.2-r2)
        # Both patched Makefiles depend on the object, but remove the OBJS
        # assignment while continuing to link $(OBJS).
        echo 'if [[ ${EBUILD_PHASE:-} == compile ]]; then export OBJS="$PN.o"; fi' >> /etc/portage/bashrc
        ;;
    x11-plugins/gkrellm-bluez-0.2-r3)
        emerge --nodeps --oneshot --usepkgonly --binpkg-changed-deps=n \
            --binpkg-respect-use=n =net-wireless/bluez-5.87
        pkg-config --exists bluez
        mkdir -p /etc/portage/{env,package.env}
        echo 'CFLAGS="${CFLAGS} -std=gnu17"' > /etc/portage/env/bluez-gnu17
        echo "=$cpv bluez-gnu17" > /etc/portage/package.env/bluez
        ;;
    x11-plugins/gkrellmss-2.6-r5)
        emerge --nodeps --oneshot --usepkgonly --binpkg-changed-deps=n \
            --binpkg-respect-use=n =media-libs/alsa-lib-1.2.16.1 =sci-libs/fftw-3.3.10-r1
        pkg-config --exists alsa fftw3
        install -Dm644 /seed/gkrellmss.patch "/etc/portage/patches/$cpv/debug.patch"
        ;;
esac
bash /seed/capture.sh "$cpv"
python3 -I - "$cpv" <<'PY'
from pathlib import Path
import hashlib, json, shutil, sys

cpv = sys.argv[1]
plan = json.loads(Path("/seed/inputs.json").read_bytes())
root = Path("/corpus")
archive = plan["archives"][cpv]
with (Path("/var/cache/distfiles") / archive["file"]).open("rb") as stream:
    digest = hashlib.file_digest(stream, "sha256").hexdigest()
if digest != archive["sha256"]:
    raise ValueError("distfile changed")
(root / "archive.sha256").write_text(digest + "\n")
work = Path("/var/tmp/portage", cpv, "work")
plugin, = [p for p in work.rglob(plan["targets"][cpv]["output"]) if p.is_file() and not p.is_symlink()]
shutil.copyfile(plugin, root / "reference.so")
PY
