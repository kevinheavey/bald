#!/bin/bash
# Only inside a fresh offline container prepared as in README.md.
set -euo pipefail
cd /text
mkdir -p /seed/distfiles
cp ./*.tar.gz /seed/distfiles/
sha256sum -c checks
python3 - <<'PY'
import json
from pathlib import Path

plan = json.loads(Path("plan.json").read_text())
release = plan["release"]
cpv = release["cpv"]
missing = []
for dep, expected in plan["dependencies"].items():
    vdb = Path("/var/db/pkg", dep)
    if not vdb.is_dir():
        missing.append(dep)
    elif set((vdb / "USE").read_text().split()) != set(expected["USE"].split()):
        print("dependency USE differs", dep, (vdb / "USE").read_text(), expected["USE"])
if missing:
    raise SystemExit("missing exact dependencies: " + " ".join(missing))

def setting(directory, data):
    if data:
        path = Path("/etc/portage", directory)
        path.mkdir(exist_ok=True)
        (path / "corpus-text").write_text(data)

setting("package.accept_keywords", release["accept_keywords"])
setting("package.use", release["package_use"] + f"={cpv} {plan['package_use']}\n")
if plan["extra_cflags"]:
    setting("env", 'CFLAGS="${CFLAGS} ' + plan["extra_cflags"] + '"\n')
    setting("package.env", f"={cpv} corpus-text\n")
Path("/seed/packages").write_text(cpv + "\n")
PY
bash /seed/configure.sh
cpv=$(cat /seed/packages)
case "$cpv" in
    app-editors/leafpad-*|app-text/a2ps-*) msgfmt --version ;;
esac
bash /seed/capture.sh "$cpv"
cp plan.json /corpus/text-plan.json
python3 - <<'PY'
import json
from pathlib import Path

plan = json.loads(Path("plan.json").read_text())
effective = json.loads(Path("/corpus/effective.json").read_text())
for key in ("CFLAGS", "CXXFLAGS"):
    flags = plan["requested"]
    if key == "CFLAGS" and plan["extra_cflags"]:
        flags += " " + plan["extra_cflags"]
    if effective[key].split() != flags.split():
        raise SystemExit(f"unexpected {key}: {effective[key]}")
if set(effective["USE"].split()) != set(plan["release"]["use"].split()):
    raise SystemExit("unexpected target USE")
PY
