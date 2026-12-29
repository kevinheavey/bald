#!/bin/bash
# In the coordinator's fresh, offline, dependency-prepared shard container.
set -euo pipefail
test -f /.dockerenv
cd /x11
sha256sum -c checksums
cpv=$1
cp=${cpv%-r[0-9]*}
cp=${cp%-[0-9]*}
repo=/var/db/repos/gentoo/$cp
cmp "${cpv#*/}.ebuild" "$repo/${cpv#*/}.ebuild"
cmp Manifest "$repo/Manifest"
for patch in files/*.patch; do
    if [[ -f $patch ]]; then cmp "$patch" "$repo/$patch"; fi
done
pkg-config --modversion $(cat modules)
python3 - "$cpv" <<'PY'
import json, sys
from pathlib import Path

plan = json.loads(Path("plan.json").read_text())
if plan["source"]["cpv"] != sys.argv[1]:
    raise SystemExit("Wrong bundle")
for dep, evidence in plan["providers"].items():
    use = Path("/var/db/pkg", dep, "USE").read_text().split()
    if set(use) != set(evidence["USE"].split()):
        raise SystemExit(f"Different USE for {dep}: {use}")
PY
install -Dm644 package.use /etc/portage/package.use/x11-retry
if [[ $cpv == app-editors/curses-hexedit-0.9.7-r1 ]]; then
    install -Dm644 files/curses-hexedit-0.9.7-ncurses-opaque.patch \
        "/etc/portage/patches/$cpv/opaque.patch"
fi
if [[ $cpv == x11-plugins/astime-2.8-r3 ]]; then
    mkdir -p /etc/portage/{env,package.env}
    printf 'CFLAGS="%s"\n' "$(cat cflags)" > /etc/portage/env/x11-astime
    printf '=%s x11-astime\n' "$cpv" > /etc/portage/package.env/x11-astime
fi
install -m644 distfiles/* "$(portageq envvar DISTDIR)/"
printf '%s\n' "$cpv" > /seed/packages
bash /seed/capture.sh "$cpv"
cp plan.json /corpus/x11-plan.json
python3 - <<'PY'
import json
from pathlib import Path

env = json.loads(Path("/corpus/effective.json").read_text())
plan = json.loads(Path("plan.json").read_text())
release = plan["release"]
for flag in ("CFLAGS", "CXXFLAGS"):
    if env[flag] != plan["requested"][flag]:
        raise SystemExit(f"Unexpected {flag}: {env[flag]}")
if set(env["USE"].split()) != set(release["use"].split()):
    raise SystemExit("Target USE differs from release")
if release["ldflags"] and env["LDFLAGS"] != release["ldflags"]:
    raise SystemExit("LDFLAGS differ from release")
PY
