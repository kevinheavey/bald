#!/usr/bin/env python3
"""Generate a standalone /seed/capture.sh for the offline Gentoo debug worker."""

import fcntl
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


HOOK = r"""
if [[ ${CATEGORY:-}/${PF:-} == '@CPV@' && ${EBUILD_PHASE:-} == compile ]]; then
    if [[ ${CATEGORY}/${PF} == app-admin/fetchlog-1.6 ]]; then
        export MAKEFLAGS='CFLAGS=-O0\ -g\ -pipe\ -Wall\ -Wcast-qual\ -Wstrict-prototypes\ -Wmissing-prototypes\ -Wmissing-declarations\ -Winline\ -Wcast-align'
    fi
    printf '%s\n' "${A:-}" >> /corpus/archives
fi
"""


def archives(path):
    # Repeated sourcing must agree. Never substitute AA or the cache listing.
    observations = {tuple(line.split()) for line in path.read_text().splitlines()}
    if len(observations) != 1:
        raise ValueError("missing or conflicting compile A")
    names = observations.pop()
    if not names or len(names) != len(set(names)):
        raise ValueError("empty or duplicate compile A")
    for name in names:
        if name in (".", "..") or "/" in name or not name.isprintable():
            raise ValueError(f"invalid distfile {name!r}")
        if not (Path("/var/cache/distfiles") / name).is_file():
            raise ValueError(f"missing distfile {name!r}")
    return " ".join(names)


def effective(path):
    # Read literal scalar declarations only. Never source the ebuild environment.
    fields = {}
    keys = "CFLAGS|CXXFLAGS|LDFLAGS|USE|INHERITED|RESTRICT|LICENSE|CHOST"
    pattern = re.compile(rf'^(?:declare (?:-\S+ )?|export )?({keys})=(.*)$')
    for line in path.read_text(errors="surrogateescape").splitlines():
        match = pattern.match(line)
        if not match:
            continue
        key, value = match.groups()
        if re.fullmatch(r'"(?:[^"\\$\x60]|\\.)*"', value):
            value = re.sub(r'\\(["\\$\x60])', r'\1', value[1:-1])
        elif re.fullmatch("'[^']*'", value):
            value = value[1:-1]
        elif not re.fullmatch(r"[\w.,/@+=:%~-]*", value):
            raise ValueError(f"unsupported saved declaration for {key}")
        fields[key] = value
    for key in ("CFLAGS", "CXXFLAGS", "LDFLAGS", "USE", "LICENSE", "RESTRICT"):
        if key not in fields or (key.endswith("FLAGS") and not fields[key].strip()):
            raise ValueError(f"missing final {key}")
    return fields


def capture(cpv):
    if not re.fullmatch(r"[\w+][\w+.-]*/[\w+][\w+.-]*-[0-9][\w+.-]*", cpv, re.ASCII):
        raise ValueError("invalid CPV")
    if cpv not in Path("/seed/packages").read_text().splitlines():
        raise ValueError("unlisted CPV")

    root = Path("/corpus")
    portage = Path("/etc/portage")
    env = Path("/var/tmp/portage", cpv, "temp/environment")
    # The shim requires a fixed /corpus. Serialize the entire attempt.
    with (portage / ".capture.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if root.exists():
            previous = Path(tempfile.mkdtemp(prefix="previous-", dir="/"))
            root.rename(previous / "corpus")
        for name in (".", "hcache", "store", "records", "records/tmp", "records/links"):
            directory = root / name
            directory.mkdir()
            directory.chmod(0o1777)
        env.unlink(missing_ok=True)
        bashrc = portage / "bashrc"
        conf = portage / "make.conf"
        original = bashrc.read_bytes() if bashrc.exists() else None
        config = conf.read_bytes()
        try:
            hook = HOOK.replace("@CPV@", cpv).encode()
            bashrc.write_bytes((original or b"") + hook)
            if original is None:
                bashrc.chmod(0o644)
            result = subprocess.run(["bash", "/seed/compile.sh", cpv, "debug"])
        finally:
            conf.write_bytes(config)
            if original is None:
                bashrc.unlink(missing_ok=True)
            else:
                bashrc.write_bytes(original)
        if result.returncode:
            raise SystemExit(result.returncode)
        status = (root / "status").read_text().strip()
        if status != "0" or int((root / "build.ns").read_text()) < 0:
            raise ValueError("invalid compile result")
        fields = effective(env)
        fields["A"] = archives(root / "archives")
        records = root / "records"
        (records / "links").rename(records / "links-bfd")
        with (records / "installed.json").open("x") as output:
            subprocess.run(["python3", "/seed/collect.py", cpv], stdout=output, check=True)
        with (root / "effective.json").open("x") as output:
            print(json.dumps(fields, sort_keys=True), file=output)
        print(cpv, fields["CFLAGS"], fields["A"])


# Generator only
def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="new capture.sh (default stdout)")
    args = parser.parse_args()
    runtime, _, _ = Path(__file__).read_text().partition("\n# Generator only\n")
    wrapper = """#!/bin/bash
set -eu
cd /
[[ $# == 1 ]] || { echo "usage: capture.sh CATEGORY/PF" >&2; exit 2; }
exec python3 -I - "$1" <<'PY'
""" + runtime + """capture(sys.argv[1])
PY
"""
    if args.out:
        with args.out.open("x") as output:
            output.write(wrapper)
        args.out.chmod(0o755)
    else:
        sys.stdout.write(wrapper)


if __name__ == "__main__":
    main()
