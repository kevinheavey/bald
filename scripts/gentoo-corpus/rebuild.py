#!/usr/bin/env python3
"""Build packages from source again, to test a Bald or to save link inputs.

    rebuild.py bald --bald /path/to/bald --results WORK/bald --packages app-misc/jq ...
    rebuild.py inputs --store WORK/inputs-store --results WORK/inputs --packages-file missing.txt

`bald` makes Bald the only linker of the package's build and installs the
result. The installed ELF files must have the paths and kinds that the
reference build recorded in --full had, and `ldd -r` must not complain about
any of them that it does not also complain about in the reference's package.
Where they differ, the package is built again with the reference linker, as
the record may be out of date.

`inputs` builds with the reference linker and saves the inputs of every link
in --store, for relink.py. Use it for packages whose records are missing or
come from a build that stopped early (check-inputs.py lists them).

--portage DIR adds the files below DIR to /etc/portage in every build, for
packages that need other settings: package.env and env for compiler flags,
package.use, package.mask or patches.

Results go to RESULTS/pkgs/<category>__<package>/result.json, and finished
packages are skipped on a rerun. As with run-tests.py, no other process may
use the --layers directory.
"""

import argparse
import collections
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
_spec = importlib.util.spec_from_file_location("run_tests", HERE / "run-tests.py")
rt = importlib.util.module_from_spec(_spec)
sys.modules["run_tests"] = rt
_spec.loader.exec_module(rt)
rb, dep_layers = rt.rb, rt.dep_layers


def installed_elf(rec: Path) -> dict[str, str | None]:
    target = json.loads((rec / "installed.json").read_text())["target_elf"]
    return {e["path"]: e.get("output_kind") for e in target}


def differences(ref: dict, bald: dict) -> dict[str, list[str]]:
    found = {"missing": sorted(ref.keys() - bald.keys()), "extra": sorted(bald.keys() - ref.keys()),
             "kind": sorted(p for p in ref.keys() & bald.keys() if ref[p] != bald[p])}
    return {k: v[:200] for k, v in found.items() if v}


def loader_complaints(rec: Path) -> list[str]:
    """What ldd -r said about Bald's files only."""
    ours = (rec / "loader").read_text().splitlines()
    if not ours or rt.read_int(rec / "refpkg.exit") != 0:
        return ours
    reference = set((rec / "loader.ref").read_text().splitlines())
    return [line for line in ours if line not in reference]


class Package:
    """One package's dependencies, and the builds made on top of them."""

    def __init__(self, args: argparse.Namespace, cp: str):
        self.args = args
        self.slug = cp.replace("/", "__")
        self.out = args.results / "pkgs" / self.slug
        self.full = args.full / "pkgs" / self.slug
        done = json.loads((self.full / "done.json").read_text())
        self.row = {k: done[k] for k in ("cp", "cpv", "keyword")}
        # The linker that built it before, or both in turn if neither did.
        self.linkers = [m for m in ("lld", "bfd") if done.get(f"{m}_exit") == 0] or ["lld", "bfd"]
        self.job = args.root / "jobs" / f"rebuild-{self.slug}"
        self.chain: list[str] = []
        self.result = {**self.row, "status": "error", "builds": {}}

    def stage(self, logf) -> bool:
        rec = self.out / "deps"
        rec.mkdir(parents=True)
        rec.chmod(0o1777)
        (self.job / "merged").mkdir(parents=True)
        self.logf = logf
        self.pool = rb.binpkg_pool(self.args, f"rebuild-{self.slug}", "~amd64")
        self.lowers, self.chain, info = rb.stage_dependencies(
            self.args, self.row, rec, self.job, logf, self.args.etc, keep_unplanned=True, pool_bind=self.pool)
        self.result["layers"] = info
        return self.lowers is not None

    def build(self, name: str, mode: str, store: Path | None = None) -> Path | None:
        """Build with the linker of `mode`; returns the records if it succeeded.
        Inputs are saved only with a store."""
        arm, rec = self.job / name, self.out / name
        for d in ("upper", "work", "merged", "store"):
            (arm / d).mkdir(parents=True)
        (arm / "store").chmod(0o1777)
        rec.mkdir()
        rec.chmod(0o1777)
        command = ["/usr/lib/corpus/rebuild-one.sh", self.row["cpv"], mode, *([] if store else ["outputs-only"])]
        cmd = rb.nspawn(self.args, arm / "merged", rec, command, self.pool)
        cmd = [f"--bind={store or arm / 'store'}:/corpus/store:idmap" if c.endswith(":/corpus/store:idmap") else c
               for c in cmd]
        binds = []
        if mode.startswith("test-"):
            binds.append(f"--bind-ro={self.args.test_linker}:{rt.TEST_LINKER_DIR}:idmap")
            if (self.full / "records/target-pkg").is_dir():
                binds.append(f"--bind-ro={self.full / 'records/target-pkg'}:/corpus/refpkg:idmap")
        i = cmd.index("--console=pipe")
        started = time.time()
        rb.mount_overlay(self.lowers, arm / "upper", arm / "work", arm / "merged")
        try:
            code = subprocess.run(cmd[:i] + binds + cmd[i:], stdout=self.logf, stderr=subprocess.STDOUT,
                                  stdin=subprocess.DEVNULL).returncode
        finally:
            subprocess.run(["umount", "-l", str(arm / "merged")], capture_output=True)
            shutil.rmtree(arm, ignore_errors=True)
        links = [json.loads(p.read_text(errors="surrogateescape")) for p in rec.glob("links*/*.json")]
        exit_code = rt.read_int(rec / "build.exit")
        self.result["builds"][name] = {
            "mode": mode, "exit": exit_code, "seconds": round(time.time() - started, 1), "links": len(links),
            "failed_links": sum(r["exit"] != 0 for r in links),
            "incomplete_links": sum(any("error" in i for i in r.get("inputs", [])) for r in links)}
        if exit_code is None:  # killed, timed out, or the container never started
            raise RuntimeError(f"{name}: no build exit status (container exit {code})")
        return rec if exit_code == 0 else None

    def save_inputs(self) -> str:
        for mode in self.linkers:
            shutil.rmtree(self.out / "ref", ignore_errors=True)
            if self.build("ref", mode, self.args.store):
                return "captured"
        return "reference-failed"

    def test_bald(self) -> str:
        mode = self.linkers[0]
        bald = self.build("bald", f"test-{mode}")
        if bald is None:
            if self.build("ref", mode) is None:
                return "both-failed"
            return "flaky" if self.build("bald2", f"test-{mode}") else "bald-failed"
        ours = installed_elf(bald)
        self.result["installed_elf"] = len(ours)
        recorded = self.full / "records"
        diff = differences(installed_elf(recorded), ours) if (recorded / "installed.json").exists() else {"record": []}
        if diff:
            ref = self.build("ref", mode)
            if ref is None:
                return "reference-failed"
            diff = differences(installed_elf(ref), ours)
        if diff:
            self.result["differences"] = diff
            return "files-differ"
        if complaints := loader_complaints(bald):
            self.result["loader"] = complaints[:100]
            return "loader-differs"
        return "built"

    def clean(self) -> None:
        for mount in reversed(rb.mounts_under(self.job)):
            subprocess.run(["umount", "-l", mount], capture_output=True)
        shutil.rmtree(self.job, ignore_errors=True)
        rb.release_binpkg_pool(self.args, f"rebuild-{self.slug}")
        rb.STORE.release(self.chain)
        for rec in [d for d in self.out.iterdir() if d.is_dir()]:
            for links in [d for d in rec.glob("links*") if d.is_dir()]:
                with open(rec / f"{links.name}.jsonl", "wb") as f:
                    for p in sorted(links.glob("*.json")):
                        f.write(p.read_bytes() + b"\n")
                subprocess.run(["zstd", "-q", "--rm", f.name], check=True)
                shutil.rmtree(links)


def run_package(args: argparse.Namespace, cp: str) -> str:
    package = Package(args, cp)
    path = package.out / "result.json"
    if path.exists():
        return json.loads(path.read_text())["status"]
    shutil.rmtree(package.out, ignore_errors=True)
    package.out.mkdir(parents=True)
    result, started = package.result, time.time()
    rb.log(args.results, f"start {result['cpv']}")
    try:
        with open(package.out / "nspawn.log", "ab") as logf:
            if package.stage(logf):
                result["status"] = package.save_inputs() if args.action == "inputs" else package.test_bald()
            else:
                result["status"] = "dependencies-failed"
                result["reason"] = result["layers"].get("fallback")
    except Exception as e:  # noqa: BLE001 - keep the run going
        result["reason"] = repr(e)[:500]
    finally:
        package.clean()
    result["seconds"] = round(time.time() - started, 1)
    path.write_text(json.dumps(result, indent=1) + "\n")
    rb.log(args.results, f"done {result['cpv']} {result['seconds']:.0f}s {result['status']} "
                         f"{result.get('reason') or ''}".rstrip())
    return result["status"]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("action", choices=["bald", "inputs"])
    ap.add_argument("--root", type=Path, default=Path("/root/gentoo-corpus"))
    ap.add_argument("--full", type=Path, default=Path("/root/gentoo-corpus/full"),
                    help="the full run's results (done.json, installed.json)")
    ap.add_argument("--results", type=Path, required=True)
    ap.add_argument("--bald", type=Path)
    ap.add_argument("--store", type=Path)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--packages", nargs="+")
    group.add_argument("--packages-file", type=Path)
    ap.add_argument("--portage", type=Path, help="extra /etc/portage files")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--jobs", type=int, default=8, help="make -j per build")
    ap.add_argument("--load", type=int, default=os.cpu_count())
    ap.add_argument("--timeout", type=int, default=4 * 3600, help="cap per build, in seconds")
    ap.add_argument("--min-free-gb", type=int, default=60)
    ap.add_argument("--layers", type=Path, help="default: ROOT/rebuild-layers")
    ap.add_argument("--layers-budget-gb", type=int, default=40)
    args = ap.parse_args()
    if (args.action == "bald") != bool(args.bald) or (args.action == "inputs") != bool(args.store):
        ap.error("`bald` needs --bald, and `inputs` needs --store")
    packages = args.packages or args.packages_file.read_text().split()
    unknown = [cp for cp in packages if not (args.full / "pkgs" / cp.replace("/", "__") / "done.json").exists()]
    if unknown:
        ap.error(f"not in {args.full}: {' '.join(unknown)}")
    os.umask(0o022)  # the build roots' top directories must be open to the portage user
    args.etc = {str(p.relative_to(args.portage)): p.read_text()
                for p in args.portage.rglob("*") if p.is_file()} if args.portage else {}
    (args.results / "pkgs").mkdir(parents=True, exist_ok=True)
    if args.bald:
        args.bald = args.bald.resolve()
        rt.setup_test_linker(args)
    else:
        # Builds run as the portage user and add their inputs themselves.
        for d in [args.store, *(args.store / f"{i:02x}" for i in range(256))]:
            d.mkdir(parents=True, exist_ok=True)
            d.chmod(0o1777)
        args.store = args.store.resolve()
    rb.install_scripts(args.root / rb.BASE_DIR)
    args.layers = args.layers or args.root / "rebuild-layers"
    args.layers.mkdir(parents=True, exist_ok=True)
    rb.STORE = dep_layers.Store(args.layers, args.layers_budget_gb << 30)
    rb.BASE_KEYS = dep_layers.vdb_keys(args.root / rb.BASE_DIR, set())
    rb.log(args.results, f"run: {len(packages)} packages, {args.workers} workers, -j{args.jobs}")

    def guarded(cp: str) -> str:
        while shutil.disk_usage(args.root).free < args.min_free_gb << 30:
            time.sleep(60)
        return run_package(args, cp)

    with ThreadPoolExecutor(args.workers) as pool:
        counts = collections.Counter(pool.map(guarded, packages))
    rb.log(args.results, f"finished: {dict(counts)}")
    return 0 if counts.keys() <= {"built", "captured"} else 1


if __name__ == "__main__":
    sys.exit(main())
