"""Count GlobalAlloc operations on a separate pair of instrumented release images."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import host_allocator as host
import link_build as link
from verified import ROOT, TARGET, tree_hash

METERS = ROOT / "audit/meters"
KEYS = ("alloc", "zeroed", "resize", "free", "requested_bytes", "released_bytes", "failed")


def diagnostic(work, source, mixed):
    original = source / "crates/bald/src"
    reg = "static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;"
    entry = "fn main() {"
    end = "    });\n}\n"
    main = (original / "main.rs").read_text()
    for key in (reg, entry, end):
        if main.count(key) != 1:
            raise ValueError("re-review the CLI entry point")
    main = main.replace(reg, "static GLOBAL: meter::Meter = meter::Meter;")
    main = main.replace(entry, entry + "\n    if meter::embedded() { return; }")
    main = main.replace(end, "    });\n    meter::report();\n}\npub mod meter;\n")
    (work / "main.rs").write_text(main)
    shutil.copyfile(METERS / "meter.rs", work / "meter.rs")
    shutil.copyfile(original / "allocator.rs", work / "allocator.rs")
    shutil.copytree(original / "allocator", work / "allocator")
    if mixed:
        actual = (original / "rattle_allocator.rs").read_text()
        if actual != (host.ALLOC / "host.rs").read_text():
            raise ValueError("host allocator changed")
        for i, name in enumerate(host.ENDPOINTS):
            pattern = rf'pub (?:unsafe )?extern "C" fn {name}\([^{{]+\{{'
            actual, count = re.subn(pattern, lambda m: m[0] + f"\n    super::meter::from_producer({i});", actual)
            if count != 1:
                raise ValueError("host signature changed")
        (work / "rattle_allocator.rs").write_text(actual)
    return original / "main.rs"


def build(root, source, directory, mixed):
    tag = "rust" if mixed else "native"
    before = tree_hash(METERS)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        work = Path(tmp)
        original = diagnostic(work, source, mixed)
        env = dict(os.environ, CARGO_TARGET_DIR=str(directory), CARGO_INCREMENTAL="0",
                   BALD_METER_MAIN=str(original), BALD_METER_SOURCE=str(work),
                   RUSTC_WRAPPER=str(METERS / "wrapper.py"))
        args = ["cargo", "rustc", "--locked", "--offline", "-j2", "--release", "--target", TARGET,
                "-p", "bald", "--bin", "bald", "--message-format=json-render-diagnostics",
                "--", "-Clink-arg=-Wl,--strip-debug", "--cfg", f'meter_digest="{before}"']
        if mixed:
            args += ["-L", f"native={root}/rust", link.RPATH, *host.flags()]
        with (root / (tag + "-meter.jsonl")).open("x") as out:
            subprocess.run(args, cwd=source, env=env, check=True, stdout=out)
        if not (work / "used").is_file() or tree_hash(METERS) != before:
            raise ValueError("wrong diagnostic build")
        output = root / tag / "meter"
        shutil.copy2(directory / TARGET / "release/bald", output)
        if mixed:
            for name in ("rattle", "trace"):
                os.link(output, root / name / "meter")


def fingerprint(root):
    info = {"source": tree_hash(METERS)}
    for name in link.IMAGES:
        exe = root / name / "meter"
        if (name != "native") != (link.LIB in link.dynamic(exe)):
            raise ValueError("incorrect diagnostic dependency")
        if name != "native" and not exe.samefile(root / "rust/meter"):
            raise ValueError("mixed diagnostic binaries differ")
        info[name] = link.file_hash(exe)
    return info


def record(root):
    link.verify(root)
    (root / "diagnostics.json").write_text(json.dumps(fingerprint(root), sort_keys=True, indent=2) + "\n")


def verify(root):
    if fingerprint(root) != json.loads((root / "diagnostics.json").read_text()):
        raise ValueError("changed diagnostic build")


def counters(result):
    if result.returncode or result.stdout or not result.stderr:
        raise ValueError(("instrumented link failed", result))
    records = []
    for line in result.stderr.decode().splitlines():
        match = re.fullmatch(r"BALD_ALLOCATIONS (\[[0-9, ]+\]) (\[[0-9, ]+\])", line)
        if not match:
            raise ValueError(("unexpected output", line))
        total, imported = map(json.loads, match.groups())
        entry = dict(zip(KEYS, total, strict=True))
        entry["producer"] = dict(zip(host.ENDPOINTS, imported, strict=True))
        if not entry["requested_bytes"] or entry["failed"]:
            raise ValueError(("unexpected allocation counts", entry))
        records.append(entry)
    return records
