#!/usr/bin/python3
"""Describe a finished corpus job root: installed packages, the target's
effective configuration and installed ELF build IDs, and the owning package
of every file a captured link read. Runs inside the job root after a build.
"""

from __future__ import annotations

import glob
import json
import os
import sys

import importlib.machinery  # noqa: E402
import importlib.util  # noqa: E402

# The shim has no .py suffix, so name the loader explicitly.
_loader = importlib.machinery.SourceFileLoader("ld_capture", "/usr/lib/corpus/ld-capture")
_spec = importlib.util.spec_from_loader("ld_capture", _loader)
_ld = importlib.util.module_from_spec(_spec)
_loader.exec_module(_ld)

VDB = "/var/db/pkg"
FIELDS = ("SLOT", "USE", "IUSE", "LICENSE", "BUILD_TIME", "repository", "KEYWORDS",
          "CFLAGS", "CXXFLAGS", "LDFLAGS", "FFLAGS", "CHOST", "EAPI", "INHERITED",
          "RESTRICT", "BINPKGMD5", "BUILD_ID")


def read(path: str) -> str | None:
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            return f.read().strip()
    except OSError:
        return None


def contents(pkgdir: str):
    text = read(os.path.join(pkgdir, "CONTENTS")) or ""
    for line in text.splitlines():
        kind, _, rest = line.partition(" ")
        if kind == "obj":
            # obj PATH MD5 MTIME
            path = rest.rsplit(" ", 2)[0]
        elif kind == "sym":
            # sym PATH -> TARGET MTIME
            path = rest.split(" -> ", 1)[0]
        elif kind == "dir":
            continue
        else:
            continue
        yield kind, path


def distfiles(cpv: str, use: str) -> list[str]:
    """Source archives the package's ebuild fetched with its installed USE."""
    try:
        import portage
        from portage.dep import use_reduce

        db = portage.db[portage.root]["porttree"].dbapi
        src, eapi = db.aux_get(cpv, ["SRC_URI", "EAPI"])
        uris = use_reduce(src, uselist=use.split(), is_src_uri=True, eapi=eapi, flat=True)
    except Exception:  # noqa: BLE001 - metadata problems must not lose the job
        return []
    files = []
    i = 0
    while i < len(uris):
        if i + 2 < len(uris) and uris[i + 1] == "->":
            files.append(uris[i + 2])
            i += 3
        else:
            files.append(uris[i].rsplit("/", 1)[-1])
            i += 1
    return sorted(set(files))


def main() -> int:
    target = sys.argv[1]
    packages = []
    owner: dict[str, str] = {}
    target_files = []
    for pkgdir in sorted(glob.glob(f"{VDB}/*/*")):
        cpv = os.path.relpath(pkgdir, VDB)
        info = {"cpv": cpv}
        for field in FIELDS:
            v = read(os.path.join(pkgdir, field))
            if v is not None:
                info[field] = v
        packages.append(info)
        for kind, path in contents(pkgdir):
            owner.setdefault(path, cpv)
            if cpv == target and kind == "obj":
                target_files.append(path)

    used: set[str] = set()
    for rec_path in glob.glob("/corpus/records/links-*/*.json"):
        with open(rec_path) as f:
            rec = json.load(f)
        for inp in rec.get("inputs", []) + rec.get("response_files", []):
            for key in ("path", "real"):
                p = inp.get(key)
                if p:
                    used.add(p if os.path.isabs(p) else os.path.normpath(os.path.join(rec["cwd"], p)))
            for link in inp.get("symlinks", []):
                used.add(link["link"])
    owners = {}
    for p in sorted(used):
        cand = [p, os.path.realpath(p)]
        for c in cand:
            if c in owner:
                owners[p] = owner[c]
                break

    elf = []
    for path in target_files:
        info = _ld.elf_info(path)
        if info.get("output_kind") not in (None, "non-elf"):
            entry = {"path": path, **info}
            try:
                entry["size"] = os.path.getsize(path)
            except OSError:
                pass
            elf.append(entry)

    target_use = next((p.get("USE", "") for p in packages if p["cpv"] == target), "")
    json.dump({"target": target, "packages": packages, "input_owners": owners,
               "target_elf": elf, "target_distfiles": distfiles(target, target_use)},
              sys.stdout, separators=(",", ":"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
