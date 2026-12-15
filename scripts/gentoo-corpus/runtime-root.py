#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17"]
# ///
"""Rebuild a package's runtime root from the Gentoo linker corpus and rerun
its startup probes.

    runtime-root.py --base URL_OR_DIR --out DIR --package dev-libs/libyaml \\
        [--outputs KEEP_DIR] [--probe]

Fetches the package's runtime.parquet row and its objects (the base root,
the dependency binpkgs and the target's own binpkg), checks each object's
SHA-256, and unpacks them into DIR/root. With --outputs, each shipped output
is replaced by KEEP_DIR/<case_id>.out, as written by

    replay.py --store DIR/store --linker /path/to/linker --keep-outputs KEEP_DIR DIR/cases

after fetch-case.py --package. With --probe, every program runs with
--version and --help and every shared library is loaded with RTLD_NOW, in a
read-only bubblewrap sandbox with no network, and each result (exit status
and the SHA-256 of stdout and stderr) is compared with the reference
linker's. Probes whose reference result was itself flaky are reported as
such. Run as root to keep file owners; otherwise files are owned by you,
which the probes do not depend on. Needs tar, zstd and bwrap.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import pyarrow.compute as pc
import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
KEEP_TEXT = 400


def load_fetch_case():
    spec = importlib.util.spec_from_file_location("fetch_case", HERE / "fetch-case.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def fetch_object(get, base: str, store: Path, obj: dict) -> Path:
    """The object's raw bytes as a file in store, verified."""
    raw = store / obj["sha256"][:2] / obj["sha256"]
    if raw.exists():
        return raw
    raw.parent.mkdir(parents=True, exist_ok=True)
    blob = get(base, obj["pack"], obj["offset"], obj["stored_size"])
    tmp = raw.with_suffix(".tmp")
    with open(tmp, "wb") as out:
        subprocess.run(["zstd", "-q", "-d", "-c"], input=blob, stdout=out, check=True)
    h = hashlib.sha256()
    with open(tmp, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    if h.hexdigest() != obj["sha256"]:
        tmp.unlink()
        raise SystemExit(f"object {obj['sha256']} failed verification")
    tmp.replace(raw)
    return raw


def untar(archive: Path, root: Path, extra: list[str]) -> None:
    owner = ["--numeric-owner", "-p"] if os.geteuid() == 0 else ["--no-same-owner"]
    subprocess.run(["tar", "-xf", str(archive), *owner, "--keep-directory-symlink", *extra, "-C", str(root)],
                   check=True)


def unpack_gpkg(gpkg: Path, root: Path, tmp: Path) -> None:
    names = subprocess.run(["tar", "-tf", str(gpkg)], capture_output=True, text=True, check=True).stdout.split()
    image = next(n for n in names if "/image.tar" in n)
    inner = Path(tempfile.mkdtemp(dir=tmp)) / Path(image).name
    with open(inner, "wb") as out:
        subprocess.run(["tar", "-xOf", str(gpkg), image], stdout=out, check=True)
    untar(inner, root, ["--strip-components=1"])
    shutil.rmtree(inner.parent)


def sandbox(root: Path, argv: list[str], timeout: float) -> dict:
    cmd = [
        "bwrap", "--ro-bind", str(root), "/", "--dev", "/dev", "--proc", "/proc",
        "--tmpfs", "/tmp", "--tmpfs", "/run", "--tmpfs", "/var/tmp",
        "--unshare-all", "--die-with-parent", "--new-session", "--cap-drop", "ALL",
        "--clearenv", "--setenv", "PATH", "/usr/local/bin:/usr/bin:/bin:/usr/sbin:/sbin",
        "--setenv", "HOME", "/tmp", "--setenv", "LC_ALL", "C", "--setenv", "TERM", "dumb",
        "--chdir", "/tmp", "--", *argv,
    ]
    try:
        proc = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"exit": "timeout", "stdout": "", "stderr": "", "text": ""}
    return {
        "exit": str(proc.returncode),
        "stdout": hashlib.sha256(proc.stdout).hexdigest()[:16],
        "stderr": hashlib.sha256(proc.stderr).hexdigest()[:16],
        "text": (proc.stdout + proc.stderr)[:KEEP_TEXT].decode("utf-8", "replace"),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--package", required=True, help="category/name")
    ap.add_argument("--outputs", type=Path, help="replay.py --keep-outputs directory to install")
    ap.add_argument("--probe", action="store_true")
    args = ap.parse_args()
    fc = load_fetch_case()
    idx = args.out / "index"
    idx.mkdir(parents=True, exist_ok=True)
    for name in ("runtime.parquet", "objects.parquet", "SHA256SUMS"):
        if not (idx / name).exists():
            (idx / name).write_bytes(fc.get(args.base, name))
    sums = dict(reversed(line.split("  ", 1)) for line in (idx / "SHA256SUMS").read_text().splitlines() if line)
    for name in ("runtime.parquet", "objects.parquet"):
        if sums.get(name) != hashlib.sha256((idx / name).read_bytes()).hexdigest():
            raise SystemExit(f"{name}: checksum mismatch with SHA256SUMS")
    table = pq.read_table(idx / "runtime.parquet")
    rows = table.filter(pc.equal(table["cp"], args.package)).to_pylist()
    if not rows:
        raise SystemExit(f"{args.package} has no runtime root in this dataset")
    row = rows[0]
    wanted = {row["base_sha256"], *row["target_binpkgs"], *(d["sha256"] for d in row["dependencies"])}
    objects = pq.read_table(idx / "objects.parquet")
    objects = {o["sha256"]: o for o in objects.filter(
        pc.is_in(objects["sha256"], value_set=__import__("pyarrow").array(sorted(wanted)))).to_pylist()}
    store = args.out / "runtime-store"
    files = {d: fetch_object(fc.get, args.base, store, objects[d]) for d in sorted(wanted)}

    root = args.out / "root"
    if root.exists():
        shutil.rmtree(root)
    root.mkdir(parents=True)
    tmp = Path(tempfile.mkdtemp(dir=args.out))
    try:
        untar(files[row["base_sha256"]], root, [])
        for d in row["dependencies"]:
            unpack_gpkg(files[d["sha256"]], root, tmp)
        for d in row["target_binpkgs"]:
            unpack_gpkg(files[d], root, tmp)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    if args.outputs:
        for o in row["outputs"]:
            src = args.outputs / f"{o['case_id']}.out"
            if not src.exists():
                raise SystemExit(f"{src} missing: replay the package's shipped cases with --keep-outputs")
            dest = root / o["path"].lstrip("/")
            mode = dest.stat().st_mode & 0o7777
            shutil.copyfile(src, dest)
            os.chmod(dest, mode)
    subprocess.run(["bwrap", "--bind", str(root), "/", "--dev", "/dev", "--proc", "/proc",
                    "--unshare-all", "--", "/sbin/ldconfig"], capture_output=True)
    print(f"runtime root for {row['cpv']} in {root}")
    if not args.probe:
        return 0
    counts: dict[str, int] = {}
    for p in row["probes"]:
        got = sandbox(root, p["argv"], row["probe_timeout"])
        same = (got["exit"] == p["exit"] and got["stdout"] == p["stdout_sha256_16"]
                and got["stderr"] == p["stderr_sha256_16"])
        verdict = "same" if same else ("differs (reference flaky)" if p["reference_flaky"] else "differs")
        counts[verdict] = counts.get(verdict, 0) + 1
        if not same:
            print(json.dumps({"probe": p["key"], "verdict": verdict, "reference": p["text"][:200],
                              "got": got["text"][:200]}))
    print(json.dumps(counts))
    return 1 if counts.get("differs") else 0


if __name__ == "__main__":
    sys.exit(main())
