"""Compare the eight generated exports in one process with four placements."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import exports
import joined
import owners
from measure import digest, measure


def controls(root, work, selected):
    run = Path(selected["run"])
    label, export, symbols, units = exports.validated(run)
    args, home = joined.link_action(label[2:], "rt_exports")
    if joined.closure(args, home) != selected["closure"]:
        raise ValueError("different inputs for joined executable and linker")
    base = exports.controls(work, export, units)
    reference = exports.check_reference(work, symbols)
    expected = selected["producer"]
    if (len(reference) != expected["records"] * 31
            or sha256(reference).hexdigest() != expected["reference_sha256"]):
        raise ValueError("different native client observation")
    shutil.copy2(root / "rattle" / exports.SONAME, work / "rattle")
    programs = {name: work / folder / "client" for name, folder in
                [("native", "direct"), ("rust", "control"), ("rattle", "rattle")]}
    if digest(programs["rust"]) != digest(programs["rattle"]):
        raise ValueError("dynamic callers differ")

    stub = work / "stub"
    stub.mkdir()
    shutil.copyfile(home / "libexports.lo", stub / "libcalls.a")
    subprocess.run([*base, "-Lnative=stub", "-lstatic=calls", "-Clink-arg=-Wl,--build-id=none",
                    "-o", "stub/client"], cwd=work, check=True)
    # Never execute the stub. Use the same final linking step as the full linker.
    programs["joined"] = work / "joined"
    joined.apply(args, stub / "client", programs["joined"])
    joined.check_sections(programs["joined"], exports.SONAME)
    for program in programs.values():
        for _ in range(2):
            out = subprocess.run([program], capture_output=True, timeout=60)
            if out.returncode or out.stderr or out.stdout != reference:
                raise ValueError(("mismatched export results", program))
    if joined.closure(args, home) != selected["closure"]:
        raise ValueError("changed link action inputs")
    return programs


def run(root, output):
    if os.getenv("LD_PRELOAD"):
        raise ValueError("use the ordinary loader environment")
    selected = owners.verify(root)
    with tempfile.TemporaryDirectory(prefix="calls_") as tmp:
        work = Path(tmp).resolve()
        programs = controls(root, work, selected)

        def check_libraries():
            if {k: exports.loaded(work / k) for k in ("control", "rattle")} != selected["producer"]["libraries"]:
                raise ValueError("different dynamic producers than the complete linkers")

        check_libraries()
        results = {}
        for case in ("short", "block", "long", "order"):
            expected = subprocess.check_output([programs["native"], case])
            results[case] = measure(programs, expected, args=[case], repeats=16)
        check_libraries()
    if selected != owners.verify(root):
        raise ValueError("changed build inputs during comparison")
    with output.open("x") as f:
        json.dump(dict(inputs=selected, measurements=results), f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    run(args.images.resolve(strict=True), args.report)
