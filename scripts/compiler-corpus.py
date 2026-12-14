#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Prepare or update the immutable source bundle and Rust compiler test catalog."""

import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from types import SimpleNamespace

import compiler_gcc as gcc
import compiler_llvm as llvm
from compiler_sources import ARCHIVES, PINS, prepare
from reference_lld import reference_lld
from script_support import sha256_file
from upstream_testsuite import ROOT

FIXTURES = ROOT / "scripts/fixtures/compiler-corpus"
MANIFEST = FIXTURES / "sources.json"
CATALOG = ROOT / "crates/bald/tests/compiler_corpus/cases.jsonl"


def bundle(work, offline):
    """Reuse the pinned release asset when available, or reproduce it locally."""
    part, = json.loads(MANIFEST.read_text())["parts"]
    target = work / part["asset"]
    if not target.exists():
        pack(work, offline)
    if not target.is_file() or sha256_file(target) != part["sha256"]:
        raise SystemExit(f"compiler corpus checksum mismatch: {target}")
    return target


def pack(work, offline):
    key = "-".join(pin[1][:12] for pin in PINS.values())
    stem = f"compiler-corpus-{key}"
    asset = work / f"{stem}.part0.tar.zst"
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        stage = Path(tmp)
        for suite in PINS:
            prepare(stage, suite, offline)
        tree = stage / "sources"
        # Keep upstream notices and the complete test subtrees, including
        # headers, generators, benchmark inputs and reference outputs.
        rev = PINS["gcc"][1]
        subprocess.run(["tar", "-xzf", work / "cache" / f"gcc-{rev}.tar.gz",
                        "-C", tree / "gcc", "--strip-components=1", "--wildcards",
                        f"gcc-{rev}/COPYING*", f"gcc-{rev}/README", f"gcc-{rev}/gcc/testsuite/README*"],
                       check=True)
        for item in (tree / "llvm").iterdir():
            if item.is_dir() and item.name not in ("SingleSource", "MultiSource", "cmake", "tools", "litsupport"):
                shutil.rmtree(item)
        origins = [f"{name} https://github.com/{repo}/tree/{rev} archive sha256 {ARCHIVES[name]}"
                   for name, (repo, rev, _) in PINS.items()]
        (tree / "SOURCES.txt").write_text("\n".join(origins) + "\n")
        with (stage / "bundle").open("wb") as output:
            subprocess.run(["tar", "--sort=name", "--mtime=@0", "--owner=0", "--group=0",
                            "--numeric-owner", "--mode=u+rwX,go+rX,go-w", "--format=gnu",
                            "-I", "zstd -q -T1 -10", "-cf", "-", "SOURCES.txt", "gcc", "llvm"],
                           cwd=tree, stdout=output, check=True)
        (stage / "bundle").replace(asset)
        files = sum(p.is_file() for p in tree.rglob("*"))
    part = dict(asset=asset.name, sha256=sha256_file(asset), bytes=asset.stat().st_size, files=files)
    manifest = dict(schema="bald.artifact", kind="sources", platform="any", name="compiler-corpus",
                    key=key, root="compiler-corpus", parts=[part], host_inputs=[], directories=[], symlinks=[])
    path = work / f"{stem}.json"
    path.write_text(json.dumps(manifest, indent=2) + "\n")
    return path


def ignore_reason(name):
    if name == "gcc.dg/tree-ssa/ssa-fre-116.c":
        return "GCC 14 produced an empty main"
    return None


def catalog(root, llvm_names, failures):
    rows = {}

    for program in gcc.discover(root, gcc.SUITES):
        names = [str(path.relative_to(root)) for path in program.files]
        units, link, timeout = gcc.recipe(program)
        row = dict(name=names[0], suite=program.suite, action="run" if program.execute else "link")
        args = [unit[len(gcc.defaults(program.files[0] if program.suite == "dg" else src)):]
                for unit, src in zip(units, program.files, strict=True)]
        if any(args):
            row["args"] = args
        if len(names) > 1:
            row["extra"] = names[1:]
        if link != units[0]:
            row["link"] = link[len(units[0]):]
        if gcc.lto_enabled(link):
            row["gnu"] = True
        if program.expect:
            row["expect"] = program.expect
        if program.archive:
            row["archive"] = True
        if timeout != 60:
            row["timeout"] = timeout
        if names[0] in rows:
            raise ValueError(f"duplicate entry point: {names[0]}")
        rows[names[0]] = row
    for name in llvm_names:
        rows[name] = dict(name=name, suite="llvm", action="lit")
    if failures.keys() - rows.keys():
        raise ValueError("reference exclusions contain unknown cases")
    for name, row in rows.items():
        reason = failures.get(name) or ignore_reason(name)
        if reason:
            row["ignore"] = reason
    return [dict(sources=json.loads(MANIFEST.read_text())["key"], c=gcc.defaults(Path("x.c")), other=gcc.defaults(Path("x.C"))),
            *(rows[name] for name in sorted(rows))]


def index(work, results):
    if results:
        report = json.loads(results.read_text())
        pins = {name: revision for name, (_, revision, _) in PINS.items()}
        if report["metadata"]["revisions"] != pins or report["metadata"]["mode"] != "plain":
            raise SystemExit("expected a full plain-mode survey of the pinned sources")
        expected = report["reference"]
        failures = {name: "reference " + row["status"] for name, row in expected.items()
                    if row["status"] != "PASS"}
    else:
        # Reproduce the recorded host qualification without silently dropping
        # targets when a local CMake probe chooses a different set.
        _, *previous = map(json.loads, CATALOG.read_text().splitlines())
        expected = {row["name"]: row for row in previous}
        failures = {name: row["ignore"] for name, row in expected.items()
                    if row.get("ignore", "").startswith("reference ")}
    archive = bundle(work, True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        stage = Path(tmp)
        subprocess.run(["tar", "-xf", archive, "-C", stage], check=True)
        build = llvm.configure(stage, stage / "llvm", {"lld": reference_lld("ld.lld")}, SimpleNamespace(mode="plain"))
        names = llvm.selection(build, "*")
        if not names:
            raise SystemExit("no LLVM cases discovered")
        header, *cases = catalog(stage / "gcc/gcc/testsuite", names, failures)
        if {row["name"] for row in cases} != expected.keys():
            raise SystemExit("case inventory changed, use --results with a matching full survey")
        print(Counter(row["suite"] for row in cases), "ignored", sum("ignore" in row for row in cases))
        CATALOG.write_text("".join(json.dumps(row, separators=(",", ":")) + "\n" for row in [header, *cases]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "pack", "index"))
    parser.add_argument("work", type=Path)
    parser.add_argument("--offline", action="store_true", help="pack from previously verified archive cache")
    parser.add_argument("--results", type=Path, help="requalify index using full expanded results.json")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    if args.action == "pack":
        print(pack(work, args.offline))
    elif args.action == "prepare":
        print(bundle(work, args.offline))
    else:
        index(work, args.results)


if __name__ == "__main__":
    main()
