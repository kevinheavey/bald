#!/usr/bin/env python3
"""Run each package's shipped programs and libraries as linked by the
reference linker and by a linker under test, and compare what they do.

For a finished package with a kept target binpkg (records/target-pkg):

1. Replay the links whose output was installed (matched by GNU build-id)
   twice, with the record's reference linker and with --linker, keeping
   both outputs. Both arms are unstripped relinks, so they differ only by
   linker.
2. Rebuild the package's runtime root: an overlay on the pinned base with
   the dependency binpkgs it had installed (same version and USE) and the
   target's own binpkg unpacked into it.
3. For each arm, put that arm's outputs at their installed paths and, in a
   read-only bubblewrap sandbox with no network and no capabilities, run
   every executable with --version and --help, and load every shared
   library with RTLD_NOW (which binds every symbol and runs constructors).
   Each probe gets a few seconds.
4. Compare exit status, stdout and stderr. A probe that differs is run
   RERUNS more times with each arm: if the reference disagrees with itself,
   or the test arm ever matches a reference run, the probe is "flaky", else
   the difference is the linker's.

This is a smoke check, not a test suite: it catches outputs that do not
load, crash at startup, lose a symbol version or constructor, or behave
differently on their first instructions. Results go to
pkgs/<pkg>/smoke-<label>.json.

    smoke-check.py --results RESULTS --linker /path/to/bald [PKG...]
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROBES = (("--version",), ("--help",))
# A library that cannot be loaded on its own because it needs symbols from
# the program that loads it (a plugin) fails either way; which missing symbol
# the loader names first depends on relocation order, which linkers may
# choose. So on "undefined symbol" print every symbol `ldd -r` cannot bind,
# sorted and once each (ldd -r reports every relocation, and linkers differ
# in how many relocations they use for a symbol: GNU ld shares a GOT slot
# through .plt.got where LLD and Bald add a PLT slot), instead of the
# loader's first one.
LIB_PROBE = """import ctypes, os, subprocess, sys
try:
    ctypes.CDLL(sys.argv[1], mode=os.RTLD_NOW)
except OSError as e:
    if "undefined symbol" not in str(e):
        raise
    proc = subprocess.run(["ldd", "-r", sys.argv[1]], capture_output=True, text=True)
    out = proc.stdout + proc.stderr
    print("cannot load alone; unbound symbols:")
    print("".join(sorted({l + chr(10) for l in out.splitlines() if "undefined symbol" in l})), end="")
    sys.exit(1)
"""
# Differing probes are rerun this many times per arm: a probe whose output
# varies between runs of either arm, or whose test output the reference also
# produces, is "flaky" rather than a linker difference.
RERUNS = 4
KEEP_TEXT = 400


def has_interp(path: Path) -> bool:
    """Whether an ELF file has a PT_INTERP header (runs as a program)."""
    with open(path, "rb") as f:
        head = f.read(64)
        if head[:4] != b"\x7fELF" or head[4] != 2:
            return False
        phoff = int.from_bytes(head[0x20:0x28], "little")
        phentsize = int.from_bytes(head[0x36:0x38], "little")
        phnum = int.from_bytes(head[0x38:0x3a], "little")
        f.seek(phoff)
        table = f.read(phentsize * phnum)
    return any(int.from_bytes(table[i * phentsize:i * phentsize + 4], "little") == 3 for i in range(phnum))


def parse_packages_index(path: Path) -> dict[str, list[dict]]:
    """CPV -> entries of a Portage binpkg Packages index."""
    by_cpv: dict[str, list[dict]] = {}
    if not path.exists():
        return by_cpv
    for block in path.read_text(errors="replace").split("\n\n")[1:]:
        entry = {}
        for line in block.splitlines():
            key, _, value = line.partition(": ")
            entry[key] = value
        if "CPV" in entry and "PATH" in entry:
            by_cpv.setdefault(entry["CPV"], []).append(entry)
    return by_cpv


BINHOST = "https://distfiles.gentoo.org/releases/amd64/binpackages/23.0/x86-64"
FETCH_LOCK = threading.Lock()


def _gpkg_entry(fileobj) -> dict:
    with tarfile.open(fileobj=fileobj, mode='r|') as pack:
        for member in pack:
            leaf = Path(member.name).name
            if not member.isfile() or not re.fullmatch(r"metadata\.tar(?:\.(?:xz|bz2|gz|zst|zstd))?", leaf):
                continue
            data = pack.extractfile(member).read()
            if leaf.endswith(('.zst', '.zstd')):
                data = subprocess.run(['zstd', '-qd', '-c'], input=data, capture_output=True, check=True).stdout
            entry = {}
            with tarfile.open(fileobj=io.BytesIO(data), mode='r:*') as archive:
                for item in archive:
                    key = Path(item.name).name
                    if item.isfile() and key == "NEEDED.ELF.2":
                        fields = archive.extractfile(item).read().decode(errors="replace").splitlines()
                        entry["ELF_PATHS"] = [cols[1] for line in fields if len(cols := line.split(";")) >= 6
                                              and cols[5] == "x86_64" and cols[1].startswith("/")]
                    if item.isfile() and key in ('CATEGORY', 'PF', 'USE', 'PROVIDES', 'REQUIRES', 'BUILD_ID'):
                        entry[key] = archive.extractfile(item).read().decode(errors='replace').strip()
            entry['CPV'] = entry['CATEGORY'] + '/' + entry['PF']
            return entry
    raise ValueError('gpkg has no metadata tarball')


def _installed_path(cpv: str, build: str) -> Path | None:
    if not build or not build.isdigit() or not re.fullmatch(r'[\w+.\-]+/[\w+.\-]+', cpv):
        return None
    category, pf = cpv.split('/')
    if category in ('.', '..'):
        return None
    name = re.sub(r'-\d+(?:\.\d+)*[a-z]?(?:_(?:alpha|beta|pre|rc|p)\d*)*(?:-r\d+)?$', '', pf)
    if not name or name in ('.', '..', pf):
        return None
    return Path(category, name, f'{pf}-{build}.gpkg.tar')


def archive_entry(path: Path) -> dict:
    stat = path.stat()
    return _entry(path, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)


@lru_cache(maxsize=16384)
def _entry(path: Path, size: int, modified: int, changed: int) -> dict:
    with path.open("rb") as f:
        return _gpkg_entry(f)


def archive_digests(path: Path) -> tuple[str, str]:
    stat = path.stat()
    return _digests(path, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)


@lru_cache(maxsize=16384)
def _digests(path: Path, size: int, modified: int, changed: int) -> tuple[str, str]:
    # The VDB uses MD5 as its build identifier. The object store uses SHA-256.
    ident, sha = hashlib.md5(usedforsecurity=False), hashlib.sha256()
    with path.open("rb") as f:
        while data := f.read(1 << 20):
            ident.update(data)
            sha.update(data)
    return ident.hexdigest(), sha.hexdigest()


def base_packages(vdb: Path) -> dict[str, tuple[set[str], list[str]]]:
    base = {}
    for p in vdb.glob("*/*/USE"):
        provides = p.with_name("PROVIDES")
        base[str(p.parent.relative_to(vdb))] = (
            set(p.read_text().split()), sonames(provides.read_text()) if provides.is_file() else [])
    return base


class Binpkgs:
    """Dependency binpkgs: the corpus's own (built from source), the
    official binhost's that builds downloaded into binpkgs/binhost-gentoo,
    and, for builds that predate that cache, the official binhost itself,
    fetched into the same cache."""

    def __init__(self, binpkgs: Path, scratch: Path):
        self.sources = [(parse_packages_index(binpkgs / "Packages"), binpkgs)]
        self.cache = binpkgs / "binhost-gentoo"
        self.sources.append((parse_packages_index(self.cache / "Packages"), self.cache))
        remote = scratch / "binhost-Packages"
        if not remote.exists() or time.time() - remote.stat().st_mtime > 86400:
            subprocess.run(["curl", "-fsSL", "--retry", "3", "-o", str(remote), f"{BINHOST}/Packages"], check=True)
        self.remote = parse_packages_index(remote)

    def lookup(self, cpv: str, use: str, build: str = "", ident: str = ""):
        """Prefer the installed build, then another build with exactly its USE.

        The downloaded cache can have no Packages file or contain builds
        since dropped from the remote index. Its build numbers may collide
        with locally assigned ones. Read the actual metadata in both cases.
        """
        want = set(use.split())
        rel = _installed_path(cpv, str(build or ""))
        local = {}
        if rel is not None:
            for _, top in self.sources:
                local[top / rel] = None
        for index, top in [*self.sources, (self.remote, self.cache)]:
            for candidate in index.get(cpv, []):
                if set(candidate.get("USE", "").split()) == want:
                    local[top / candidate["PATH"]] = None
        fallback = None
        for path in local:
            if not path.is_file():
                continue
            entry = archive_entry(path)
            if entry["CPV"] != cpv or set(entry.get("USE", "").split()) != want:
                continue
            # Hash whole files only when two usable builds must be distinguished.
            # The final choice is fingerprinted again for the smoke result.
            if fallback is None:
                fallback = entry, path
                if not ident:
                    break
            elif archive_digests(fallback[1])[0] == ident.lower():
                break
            elif archive_digests(path)[0] == ident.lower():
                fallback = entry, path
                break
        if fallback:
            entry, path = fallback
            return entry, lambda: path
        for candidate in self.remote.get(cpv, []):
            if (self.cache / candidate["PATH"]).exists() or set(candidate.get("USE", "").split()) != want:
                continue

            def download(entry=candidate):
                path = self.fetch(entry)
                if path is None:
                    return None
                actual = archive_entry(path)
                if actual["CPV"] != cpv or set(actual.get("USE", "").split()) != want:
                    return None
                for field in ("PROVIDES", "REQUIRES"):
                    if sonames(actual.get(field, "")) != sonames(entry.get(field, "")):
                        return None
                return path

            return candidate, download
        return None

    def fetch(self, entry: dict) -> Path | None:
        dest = self.cache / entry["PATH"]
        with FETCH_LOCK:
            if not dest.exists():
                dest.parent.mkdir(parents=True, exist_ok=True)
                tmp = dest.with_name(dest.name + ".part")
                subprocess.run(["curl", "-fsSL", "--retry", "3", "-o", str(tmp), f"{BINHOST}/{entry['PATH']}"],
                               check=True)
                if entry.get("SIZE") and tmp.stat().st_size != int(entry["SIZE"]):
                    tmp.unlink()
                    return None
                tmp.replace(dest)
        return dest


def sonames(field: str) -> list[str]:
    """The x86_64 sonames of a PROVIDES or REQUIRES value."""
    out, take = [], False
    for token in field.split():
        if token.endswith(":"):
            take = token == "x86_64:"
        elif take:
            out.append(token)
    return out


def provided_names(entry: dict):
    yield from sonames(entry.get("PROVIDES", ""))
    # A DT_NEEDED containing a slash names a file. The PROVIDES field
    # may list just its soname, so match the exact recorded path too.
    yield from entry.get("ELF_PATHS", ())


def runtime_closure(target_requires: list[str], candidates: dict[str, dict]) -> set[str]:
    """Packages (beyond the base) providing the target's required sonames,
    and theirs in turn. Build-only dependencies stay out of the root."""
    providers: dict[str, list[str]] = {}
    for cpv, entry in candidates.items():
        for so in provided_names(entry):
            providers.setdefault(so, []).append(cpv)
    chosen: set[str] = set()
    queue = list(target_requires)
    while queue:
        for cpv in providers.get(queue.pop(), []):
            if cpv not in chosen:
                chosen.add(cpv)
                queue.extend(sonames(candidates[cpv].get("REQUIRES", "")))
    return chosen


def runtime_plan(installed: dict, gpkgs: list[Path], binpkgs: Binpkgs,
                 base_use: dict[str, tuple[set[str], list[str]]]) -> tuple[dict[str, Path | None], list[str]]:
    """The dependency binpkgs a package's runtime root needs on top of the
    base: {cpv: local gpkg path (None if it could not be fetched)}, and the
    dependencies with no binpkg at all. build-dataset.py publishes the same
    set."""
    missing, found = [], {}
    for p in installed.get("packages", []):
        cpv = p["cpv"]
        if cpv == installed.get("target") or (cpv in base_use and base_use[cpv][0] == set(p.get("USE", "").split())):
            continue
        hit = binpkgs.lookup(cpv, p.get("USE", ""), p.get("BUILD_ID", ""), p.get("BINPKGMD5", ""))
        if hit is None:
            missing.append(cpv)
        else:
            found[cpv] = hit
    target_requires = [so for g in gpkgs for so in sonames(archive_entry(g).get("REQUIRES", ""))]
    needed = runtime_closure(target_requires, {cpv: hit[0] for cpv, hit in found.items()})
    if missing and target_requires:
        # A build-only dependency may never have had a matching binary
        # package. Ignore it only if the selected packages and the part
        # of the base actually installed cover every declared requirement.
        available, required = set(), set(target_requires)
        for p in installed.get("packages", []):
            prior = base_use.get(p["cpv"])
            if prior and p["cpv"] != installed.get("target") and prior[0] == set(p.get("USE", "").split()):
                available.update(prior[1])
        for g in gpkgs:
            available.update(provided_names(archive_entry(g)))
        for cpv in needed:
            entry = found[cpv][0]
            available.update(provided_names(entry))
            required.update(sonames(entry.get("REQUIRES", "")))
        if required <= available:
            missing.clear()
    gpkgs_needed = {cpv: found[cpv][1]() for cpv in sorted(needed)}
    missing += [cpv for cpv, g in gpkgs_needed.items() if g is None]
    return gpkgs_needed, missing


def unpack_gpkg(gpkg: Path, root: Path, tmp: Path) -> None:
    """Unpack a gpkg's image into root, owners and modes preserved."""
    names = subprocess.run(["tar", "-tf", str(gpkg)], capture_output=True, text=True, check=True).stdout.split()
    image = next(n for n in names if "/image.tar" in n)
    inner = Path(tempfile.mkdtemp(dir=tmp)) / Path(image).name
    with open(inner, "wb") as out:
        subprocess.run(["tar", "-xOf", str(gpkg), image], stdout=out, check=True)
    subprocess.run(["tar", "-xpf", str(inner), "--numeric-owner", "--keep-directory-symlink",
                    "--strip-components=1", "-C", str(root)],
                   check=True, capture_output=True)
    inner.unlink()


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
        return {"exit": "timeout"}
    return {
        "exit": proc.returncode,
        "stdout": hashlib.sha256(proc.stdout).hexdigest()[:16],
        "stderr": hashlib.sha256(proc.stderr).hexdigest()[:16],
        "text": (proc.stdout + proc.stderr)[:KEEP_TEXT].decode("utf-8", "replace"),
    }


def same(a: dict, b: dict) -> bool:
    return all(a.get(k) == b.get(k) for k in ("exit", "stdout", "stderr"))


def place(root: Path, outputs: dict[str, Path], modes: dict[str, int]) -> None:
    for path, src in outputs.items():
        dest = root / path.lstrip("/")
        tmp = dest.with_name(f".{dest.name}.smoke")
        shutil.copyfile(src, tmp)
        os.chmod(tmp, modes[path])
        tmp.replace(dest)


def replay(records: list[Path], linker: str, keep: Path, scratch: Path) -> dict[str, dict]:
    out = keep.with_suffix(".json")
    subprocess.run([sys.executable, str(HERE / "replay.py"), "--linker", linker, "--jobs", "4",
                    "--scratch", str(scratch), "--keep-outputs", str(keep), "--json", str(out),
                    *map(str, records)], capture_output=True, check=True)
    return {Path(r["record"]).stem: r for r in json.loads(out.read_text())}


def check_package(args, pkg: Path, binpkgs: Binpkgs, base_use: dict[str, tuple[set[str], list[str]]]) -> dict:
    result: dict = {"package": pkg.name, "label": args.label, "linker": args.linker}
    rec = pkg / "records"
    done = json.loads((pkg / "done.json").read_text())
    links = rec / ("links-lld" if done.get("lld_exit") == 0 else "links-bfd")
    gpkgs = sorted((rec / "target-pkg").rglob("*.gpkg.tar"))
    if not gpkgs or not links.is_dir():
        result["status"] = "no-target-package"
        return result
    installed = json.loads((rec / "installed.json").read_text())
    by_id: dict[str, list[str]] = {}
    for elf in installed.get("target_elf", []):
        if elf.get("output_build_id"):
            by_id.setdefault(elf["output_build_id"], []).append(elf["path"])
    shipped: dict[str, Path] = {}
    for r in sorted(links.glob("*.json")):
        record = json.loads(r.read_text())
        if record.get("exit") == 0 and record.get("output_build_id") in by_id:
            shipped[record["output_build_id"]] = r
    if not shipped:
        result["status"] = "no-shipped-links"
        return result

    work = Path(tempfile.mkdtemp(dir=args.scratch, prefix=f"smoke-{pkg.name}-"))
    timings = result["timings"] = {}
    t0 = time.monotonic()
    merged = work / "merged"
    mounted = False
    try:
        arms = {}
        for arm, linker in (("ref", "ref"), ("test", args.linker)):
            replays = replay(list(shipped.values()), linker, work / f"keep-{arm}", args.scratch)
            arms[arm] = {bid: Path(replays[r.stem]["kept"]) for bid, r in shipped.items()
                         if replays.get(r.stem, {}).get("kept")}
            result[f"{arm}_relink"] = {r.stem: [replays.get(r.stem, {}).get("status"),
                                                (replays.get(r.stem, {}).get("output_sha256") or "")[:16]]
                                       for r in shipped.values()}
        timings["relink"] = round(time.monotonic() - t0, 2)
        ids = sorted(set(arms["ref"]) & set(arms["test"]))
        if not ids:
            result["status"] = "relink-failed"
            return result

        for d in ("upper", "work", "merged"):
            (work / d).mkdir()
        subprocess.run(["mount", "-t", "overlay", "overlay", "-o",
                        f"lowerdir={args.root / 'base'},upperdir={work / 'upper'},workdir={work / 'work'}",
                        str(merged)], check=True)
        mounted = True
        gpkgs_needed, missing = runtime_plan(installed, gpkgs, binpkgs, base_use)
        with ThreadPoolExecutor(8) as pool:
            list(pool.map(lambda g: unpack_gpkg(g, merged, work), [g for g in gpkgs_needed.values() if g]))
        result["deps_installed"] = len(gpkgs_needed)
        result["deps_missing"] = missing
        result["runtime_archives"] = {
            "targets": [archive_digests(g)[1] for g in gpkgs],
            "dependencies": {cpv: archive_digests(g)[1] for cpv, g in gpkgs_needed.items() if g},
        }
        for g in gpkgs:
            unpack_gpkg(g, merged, work)
        subprocess.run(["chroot", str(merged), "/sbin/ldconfig"], capture_output=True)
        timings["root"] = round(time.monotonic() - t0 - timings["relink"], 2)

        files = {path: arms_bid for arms_bid in ids for path in by_id[arms_bid]
                 if (merged / path.lstrip("/")).is_file()}
        modes = {path: (merged / path.lstrip("/")).stat().st_mode & 0o7777 for path in files}
        programs = {path for path, bid in files.items() if has_interp(arms["ref"][bid])}

        def probes_for(path: str) -> list[tuple[str, ...]]:
            if path in programs:
                return [(path, *p) for p in PROBES]
            return [("/usr/bin/python3", "-c", LIB_PROBE, path)]

        def run_arm(arm: str, only: set | None = None) -> dict:
            place(merged, {path: arms[arm][bid] for path, bid in files.items()}, modes)
            out = {}
            for path in files:
                for argv in probes_for(path):
                    key = " ".join((path, *argv[1:])) if path in programs else f"{path} dlopen"
                    if only is None or key in only:
                        out[key] = sandbox(merged, list(argv), args.probe_timeout)
            return out

        ref = run_arm("ref")
        test = run_arm("test")
        differing = {k for k in ref if not same(ref[k], test.get(k, {}))}
        reruns = [(run_arm("ref", differing), run_arm("test", differing))
                  for _ in range(RERUNS)] if differing else []
        probes = {}
        for k in ref:
            verdict = "same"
            if k in differing:
                ref_runs = [ref[k], *(r[k] for r, _ in reruns)]
                test_runs = [test.get(k, {}), *(t[k] for _, t in reruns)]
                ref_varies = any(not same(ref[k], r) for r in ref_runs)
                overlap = any(same(t, r) for t in test_runs for r in ref_runs)
                verdict = "flaky" if ref_varies or overlap else "differs"
            probes[k] = {"verdict": verdict, "ref": ref[k], "test": test.get(k)}
        result["probes"] = probes
        timings["probes"] = round(time.monotonic() - t0 - timings["relink"] - timings["root"], 2)
        counts: dict[str, int] = {}
        for p in probes.values():
            counts[p["verdict"]] = counts.get(p["verdict"], 0) + 1
        result["counts"] = counts
        result["status"] = "differs" if counts.get("differs") else "ok"
        return result
    except subprocess.CalledProcessError as e:
        result["status"] = "error"
        result["error"] = f"{e.cmd[:3]}: {(e.stderr or b'')[-500:]!r}"
        return result
    finally:
        if mounted:
            subprocess.run(["umount", str(merged)], capture_output=True)
        shutil.rmtree(work, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", type=Path, default=Path("/root/gentoo-corpus"))
    ap.add_argument("--results", type=Path, required=True)
    ap.add_argument("--linker", required=True, help="linker under test (path)")
    ap.add_argument("--label", default="bald")
    ap.add_argument("--scratch", type=Path, default=Path("/root/gentoo-corpus/scratch"))
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--probe-timeout", type=float, default=5.0)
    ap.add_argument("--redo", action="store_true", help="recheck packages that already have results")
    ap.add_argument("packages", nargs="*", help="category/name (default: every finished package)")
    args = ap.parse_args()
    args.scratch.mkdir(parents=True, exist_ok=True)
    args.linker = str(Path(args.linker).resolve())

    binpkgs = Binpkgs(args.root / "binpkgs", args.scratch)
    vdb = args.root / "base" / "var/db/pkg"
    base_use = base_packages(vdb)
    pkgs = ([args.results / "pkgs" / p.replace("/", "__") for p in args.packages] if args.packages
            else sorted(p.parent for p in (args.results / "pkgs").glob("*/done.json")))
    pkgs = [p for p in pkgs if args.redo or not (p / f"smoke-{args.label}.json").exists()]

    def one(pkg: Path) -> None:
        start = time.monotonic()
        try:
            result = check_package(args, pkg, binpkgs, base_use)
        except Exception as e:  # one package's surprise must not stop the run
            result = {"package": pkg.name, "status": "error", "error": repr(e)[:500]}
        result["seconds"] = round(time.monotonic() - start, 1)
        tmp = pkg / f".smoke-{args.label}.json.tmp"
        tmp.write_text(json.dumps(result, indent=1) + "\n")
        tmp.replace(pkg / f"smoke-{args.label}.json")
        print(pkg.name, result["status"], json.dumps(result.get("counts", {})), result["seconds"], flush=True)

    with ThreadPoolExecutor(args.workers) as pool:
        list(pool.map(one, pkgs))
    return 0


if __name__ == "__main__":
    sys.exit(main())
