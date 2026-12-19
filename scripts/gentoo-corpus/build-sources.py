#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17"]
# ///
"""Assemble the corresponding-sources dataset for the Gentoo linker corpus.

    build-sources.py --dataset DATASET --results RESULTS... --out OUT

Every copyleft package whose object code is in the published corpus (a
package with published cases, the owner of a published input, or a package
in a published runtime root: the base root's packages and each root's
dependency and target binpkgs, see runtime.parquet) gets its
source archives, exactly as the pinned ebuild fetched them with the USE flags
it was built with, plus its ebuild directory (ebuild, patches, Manifest).
The tree's eclasses are included once. Archives come from WORK/sources
(kept during the build) or WORK/distfiles, else from the Gentoo mirror, and
every archive is checked against the Manifest's size and BLAKE2B digest.

    OUT/distfiles/<xx>/<name>   source archives (Gentoo mirror layout)
    OUT/gentoo/<cat>/<pkg>/     ebuild directories from the pinned tree
    OUT/gentoo/eclass/
    OUT/sources.parquet         package -> archive, size, SHA-256, license
    OUT/README.md, OUT/SHA256SUMS
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import urllib.request
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

COPYLEFT = re.compile(r"(^|[^A])(GPL|LGPL|AGPL|MPL|EPL|CDDL|OSL|EUPL|CeCILL|Sleepycat|QPL)")
MIRROR = "https://distfiles.gentoo.org/distfiles"
RESOLVE = r'''
import json, sys
import portage
from portage.dep import use_reduce
db = portage.db[portage.root]["porttree"].dbapi
out = {}
for cpv, use in json.load(sys.stdin).items():
    try:
        src, eapi = db.aux_get(cpv, ["SRC_URI", "EAPI"])
        uris = use_reduce(src, uselist=use.split(), is_src_uri=True, eapi=eapi, flat=True)
    except Exception as e:
        out[cpv] = {"error": str(e)}
        continue
    files, origin, i = [], {}, 0
    while i < len(uris):
        if i + 2 < len(uris) and uris[i + 1] == "->":
            name, url, i = uris[i + 2], uris[i], i + 3
        else:
            name, url, i = uris[i].rsplit("/", 1)[-1], uris[i], i + 1
        files.append(name)
        origin.setdefault(name, url)
    out[cpv] = {"files": sorted(set(files)), "urls": origin}
json.dump(out, sys.stdout)
'''


def manifest(tree: Path, cp: str) -> dict[str, dict]:
    entries = {}
    path = tree / cp / "Manifest"
    if not path.exists():
        return entries
    for line in path.read_text().splitlines():
        parts = line.split()
        if parts and parts[0] == "DIST":
            entry = {"size": int(parts[2])}
            for k, v in zip(parts[3::2], parts[4::2]):
                entry[k] = v.lower()
            entries[parts[1]] = entry
    return entries


def verify(path: Path, expect: dict) -> str | None:
    """Return the SHA-256 if size and BLAKE2B match the Manifest."""
    if path.stat().st_size != expect["size"]:
        return None
    b2, s256 = hashlib.blake2b(), hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            b2.update(chunk)
            s256.update(chunk)
    if "BLAKE2B" in expect and b2.hexdigest() != expect["BLAKE2B"]:
        return None
    return s256.hexdigest()


def fetch(name: str, urls: list[str], dest: Path) -> bool:
    for url in urls:
        tmp = dest.with_suffix(dest.suffix + ".part")
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "gentoo-linker-corpus-sources/1"})
            with urllib.request.urlopen(req, timeout=300) as resp, open(tmp, "wb") as f:
                shutil.copyfileobj(resp, f, 1 << 20)
            tmp.replace(dest)
            return True
        except OSError:
            tmp.unlink(missing_ok=True)
    return False


def dist_path(name: str) -> str:
    """`xx/name`: the Gentoo mirror layout (GLEP 75), whose 8-bit directories
    from the BLAKE2B hash of the name keep each under the Hub's 10,000-file
    directory limit."""
    return f"{hashlib.blake2b(name.encode()).hexdigest()[:2]}/{name}"


def mirror_url(name: str) -> str:
    return f"{MIRROR}/{dist_path(name)}"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dataset", type=Path, required=True, help="built corpus dataset directory")
    ap.add_argument("--results", type=Path, action="append", required=True)
    ap.add_argument("--work", type=Path, default=Path("/root/gentoo-corpus"))
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--tree-commit", required=True)
    args = ap.parse_args()
    base = args.work / "base"
    tree = base / "var/db/repos/gentoo"

    # Which packages contribute object code, and with which USE flags.
    inv = pq.read_table(args.dataset / "invocations.parquet", columns=["cpv", "inputs"]).to_pylist()
    contributing = {c["cpv"] for c in inv}
    for c in inv:
        contributing.update(i["owner"] for i in c["inputs"] if i["owner"])
    runtime = args.dataset / "runtime.parquet"
    if runtime.exists():
        for row in pq.read_table(runtime, columns=["cpv", "dependencies"]).to_pylist():
            contributing.add(row["cpv"])
            contributing.update(d["cpv"] for d in row["dependencies"])
        vdb = base / "var/db/pkg"
        contributing.update(f"{c.name}/{p.name}" for c in vdb.iterdir() for p in c.iterdir())
    info: dict[str, dict] = {}
    for results in args.results:
        for inst in results.glob("pkgs/*/records/installed.json"):
            try:
                data = json.loads(inst.read_text())
            except (OSError, ValueError):
                continue
            for p in data.get("packages", []):
                if p["cpv"] in contributing:
                    info.setdefault(p["cpv"], p)
    # Test-build cases (test-cases.py) compiled their package with USE=test,
    # which can fetch more archives: its sources cover both builds.
    for results in args.results:
        for done in results.glob("pkgs/*/done.json"):
            d = json.loads(done.read_text())
            if d.get("origin") == "test-build" and d["cpv"] in info:
                use = info[d["cpv"]].get("USE", "").split()
                if "test" not in use:
                    info[d["cpv"]] = {**info[d["cpv"]], "USE": " ".join([*use, "test"])}
    needed = {cpv: p for cpv, p in info.items() if COPYLEFT.search(p.get("LICENSE", ""))}
    print(f"{len(contributing)} contributing packages, {len(needed)} copyleft", file=sys.stderr)

    # Python in the chroot touches the base's /tmp, whose time is part of
    # the published base root (build-dataset.py base_object): keep it.
    tmp_times = (base / "tmp").stat()
    try:
        resolved = json.loads(subprocess.run(
            ["chroot", str(base), "python3", "-c", RESOLVE],
            input=json.dumps({cpv: p.get("USE", "") for cpv, p in needed.items()}),
            capture_output=True, text=True, check=True).stdout)
    finally:
        os.utime(base / "tmp", ns=(tmp_times.st_atime_ns, tmp_times.st_mtime_ns))

    (args.out / "distfiles").mkdir(parents=True, exist_ok=True)
    rows, problems = [], []
    for cpv in sorted(needed):
        cp = re.match(r"(.+)-\d[^-]*(?:-r\d+)?$", cpv).group(1)
        r = resolved.get(cpv, {})
        installed_ebuild = None
        if "error" in r:
            # Base packages can be older than the pinned tree: take the
            # archive list and ebuild the installed package recorded.
            vdb_dir = base / "var/db/pkg" / cpv
            env = subprocess.run(["bzcat", str(vdb_dir / "environment.bz2")], capture_output=True,
                                 text=True).stdout if vdb_dir.is_dir() else ""
            m = re.search(r'^declare -x A="([^"]*)"', env, re.M)
            if m is None:
                problems.append({"cpv": cpv, "file": "", "problem": r["error"]})
                continue
            r = {"files": sorted(set(m.group(1).split())), "urls": {}}
            installed_ebuild = vdb_dir / f"{cpv.split('/')[1]}.ebuild"
        dist = manifest(tree, cp)
        for name in r["files"]:
            expect = dist.get(name)
            dest = args.out / "distfiles" / dist_path(name)
            dest.parent.mkdir(exist_ok=True)
            if expect is None:
                problems.append({"cpv": cpv, "file": name, "problem": "not in Manifest"})
                continue
            digest = verify(dest, expect) if dest.exists() else None
            if digest is None:
                for local in (args.work / "sources" / name, args.work / "distfiles" / name):
                    if local.exists() and verify(local, expect):
                        dest.unlink(missing_ok=True)
                        os.link(local, dest)
                        break
                else:
                    fetch(name, [mirror_url(name), r["urls"].get(name, "")], dest)
                digest = verify(dest, expect) if dest.exists() else None
            if digest is None:
                dest.unlink(missing_ok=True)
                problems.append({"cpv": cpv, "file": name, "problem": "unavailable or checksum mismatch"})
                continue
            rows.append({"cpv": cpv, "file": f"distfiles/{dist_path(name)}", "size": expect["size"],
                         "sha256": digest, "license": needed[cpv].get("LICENSE", "")})
        # Ebuild directory: the ebuild, its patches and the Manifest.
        src_dir = tree / cp
        dst_dir = args.out / "gentoo" / cp
        if src_dir.exists() and not dst_dir.exists():
            shutil.copytree(src_dir, dst_dir)
        if installed_ebuild is not None and installed_ebuild.exists():
            dst_dir.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(installed_ebuild, dst_dir / installed_ebuild.name)
    if not (args.out / "gentoo" / "eclass").exists():
        shutil.copytree(tree / "eclass", args.out / "gentoo" / "eclass")
    for name in ("licenses", "profiles"):
        if not (args.out / "gentoo" / name).exists():
            shutil.copytree(tree / name, args.out / "gentoo" / name, symlinks=True)

    pq.write_table(pa.Table.from_pylist(rows), args.out / "sources.parquet", compression="zstd")
    pq.write_table(pa.Table.from_pylist(problems or [{"cpv": "", "file": "", "problem": ""}]),
                   args.out / "problems.parquet", compression="zstd")
    total = sum(r["size"] for r in rows)
    (args.out / "README.md").write_text(f"""---
pretty_name: Gentoo linker corpus sources
license: other
license_name: per-package-upstream-licenses
---

# Gentoo linker corpus: corresponding sources

Source archives and Gentoo build instructions for every copyleft-licensed
package whose object code appears in
[kheavey/gentoo-linker-corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus).
The archives are exactly the files the Gentoo ebuilds fetched (checked against
each package's `Manifest`), for the USE flags the packages were built with.

| | |
| --- | --- |
| Gentoo tree | [`{args.tree_commit[:9]}`](https://github.com/gentoo/gentoo/tree/{args.tree_commit}) |
| Packages | {len({r["cpv"] for r in rows}):,} |
| Archives | {len(rows):,} ({total / 1e9:.1f} GB) |

- `distfiles/xx/`: source archives, laid out as on Gentoo mirrors (`xx` is
  the first byte of the BLAKE2B hash of the file name).
- `gentoo/<category>/<package>/`: the ebuild, patches (`files/`) and `Manifest`
  from the pinned tree, with `gentoo/eclass/`, `gentoo/profiles/` and
  `gentoo/licenses/`. Together with the archives these rebuild the binaries.
- `sources.parquet`: package, archive, size, SHA-256 and license.
- `problems.parquet`: archives that could not be provided, if any.

Permissively licensed packages are not included; their license texts are in the
corpus's `LICENSES.md`.
""")
    sums = []
    for p in sorted(args.out.rglob("*")):
        if p.is_file() and p.name != "SHA256SUMS" and ("distfiles" in p.relative_to(args.out).parts[:1] or p.suffix in (".parquet", ".md")):
            h = hashlib.sha256()
            with open(p, "rb") as f:
                while chunk := f.read(1 << 20):
                    h.update(chunk)
            sums.append(f"{h.hexdigest()}  {p.relative_to(args.out)}")
    (args.out / "SHA256SUMS").write_text("\n".join(sums) + "\n")
    print(json.dumps({"packages": len({r["cpv"] for r in rows}), "archives": len(rows),
                      "bytes": total, "problems": len(problems)}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
