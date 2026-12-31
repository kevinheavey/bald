"""Supplemental resolution tests using the installed GNU ld 2.44.

Keep these results separate. Rebuild a private copy with only the literal
x86-64 reference-linker path changed. No compiler, Bald or test tree edits.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import exports
import integration as suite
from integration_report import validate_calls

IMAGES = ("native", "rust", "rattle", "joined")
PINNED = '"/opt/bald-test/binutils-2.44/bin/ld"'


def sources(work, bfd):
    source = suite.CRATE / "tests" / suite.SUITES["resolution"]
    folder = work / "resolution"
    shutil.copytree(source.parent, folder)
    changed = {}
    for part in folder.rglob("*.rs"):
        text = part.read_text()
        n = text.count(PINNED)
        if n:
            changed[str(part.relative_to(folder))] = n
            part.write_text(text.replace(PINNED, json.dumps(bfd)))
    if not changed:
        raise ValueError("no hardcoded paths in this revision")
    return folder / source.name, changed


def inputs(root, bfd):
    live = suite.selection(root, "joined")
    harnesses = json.loads((root / "harnesses/inputs.json").read_text())
    if harnesses["resolution"]["source"] != suite.source_hash("resolution"):
        raise ValueError("resolution sources have changed")
    return dict(build=live, tests=harnesses, gnu_ld=bfd, gnu_sha256=suite.digest(Path(bfd)))


def check(root, earlier, report, artifacts):
    bfd = suite.system_bfd()
    if not bfd or not Path(bfd).is_absolute():
        raise ValueError("these tests require a local GNU ld 2.44")
    start = inputs(root, bfd)
    meta = json.loads((earlier / "inputs.json").read_text())
    if meta["tests"] != start["tests"] or meta["build"]["images"] != start["build"]["images"]:
        raise ValueError("cannot combine unrelated results")
    rows = list(map(json.loads, (earlier / "resolution.jsonl").read_text().splitlines()))
    order = suite.names(root / "harnesses/resolution")
    if [r["name"] for r in rows] != order:
        raise ValueError("expected complete earlier results")
    selection = [r["name"] for r in rows if any("GNU ld 2.44" in reason for reason in r["skips"])]
    if not selection:
        raise ValueError("no GNU ld 2.44 skips in earlier results")
    report.mkdir(parents=True)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        work = Path(tmp)
        test, changes = sources(work, bfd)
        after = suite.tree_hash(test.parent)
        binary = work / "with_system_reference"
        args = suite.compiler(artifacts)
        env = dict(os.environ, CARGO_MANIFEST_DIR=str(suite.CRATE), CARGO_BIN_EXE_bald="bald")
        subprocess.run([*args, test, "-o", binary], env=env, cwd=suite.CRATE, check=True)
        if suite.names(binary) != order:
            raise ValueError("the set of tests changed")
        info = dict(**start, path_changes=changes, patched=after, binary=suite.digest(binary), names=selection)
        (report / "inputs.json").write_text(json.dumps(info, sort_keys=True, indent=2) + "\n")
        print("GNU reference retest", bfd, "cases", len(selection), flush=True)
        failed = False
        images = IMAGES + (("trace",) if "producer" in start["build"] else ())
        operations = set(exports.operations(start["build"]).values()) if "trace" in images else None
        for image in images:
            rows = []
            with (report / (image + ".jsonl")).open("x") as out:
                for name in selection:
                    result = suite.run_one(binary, name, root, image)
                    validate_calls(image, result, operations)
                    print(json.dumps(dict(name=name, **result)), file=out, flush=True)
                    rows.append(result)
                    if not result["ok"] or not result["direct"]:
                        print(image, name, "failed or no execution", result["exit"], result["skips"], flush=True)
                        failed = True
            print(image, "passed", sum(r["ok"] for r in rows), "invoked", sum(bool(r["direct"]) for r in rows),
                  "with producer calls", sum(bool(r["calls"]) for r in rows),
                  "with skip messages", sum(bool(r["skips"]) for r in rows), flush=True)
            if image == "trace" and not all(r["calls"] for r in rows):
                raise ValueError("missing producer calls in instrumented reference run")
        if (inputs(root, bfd) != start or suite.tree_hash(test.parent) != after or
                suite.digest(binary) != info["binary"]):
            raise ValueError("inputs changed during supplemental tests")
        return failed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("earlier", type=Path)
    parser.add_argument("output", type=Path)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        raise SystemExit(check(options.images.resolve(), options.earlier, options.output, suite.support(Path(tmp))))
