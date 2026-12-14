#!/usr/bin/env python3
"""Validate upstream zlib's versioned GNU library and its minigzip client."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from script_support import load_script, sha256_file
from static_elf_verification import require

checks = load_script("verify-validator-minigzip.py")
LIB = "libz.so.1.3.1"


def build(args, work, stage, target, dependency, digest, after=()):
    dest = work.parent / f"{stage}-{target.split('.')[0]}"
    env = dict(checks.environment(), SNAPSHOT=str(args.snapshot), DRIVER=str(work.parent / "ld.bfd"),
               DEST=str(dest))
    incremental = target == LIB and not args.full
    layout = "--incremental" if incremental else "--no-incremental"
    flags = f"-B../shim/ -fuse-ld=bfd -Wl,--no-fork,{layout},--stats"
    expected = "replace-link" if incremental and stage != "cold" else "startup"
    run = subprocess.run(["make", "-j2", target, f"LDFLAGS={flags}"], env=env, cwd=work,
                         capture_output=True, text=True, timeout=120)
    routes = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", run.stderr, re.M)
    require(run.returncode == 0 and routes == [expected], f"{dest}: expected {expected}\n{run.stderr}")
    manifest = json.loads((dest / "manifest.json").read_bytes())
    selected = [f["sha256"] for f in manifest["files"] if Path(f["path"]).name == dependency]
    require(selected == [digest], f"{dest}: wrong {dependency} input")
    image = manifest["output_sha256"]
    require(sha256_file(work / target) == image, f"{dest}: wrong output")
    print(stage, target, routes[0], checks.validate(args.validator, dest, after), flush=True)
    return dest / image


def reject_reparented(validator, capture, name, old, new):
    # Change only the proposed parent to another, earlier node. Preserve
    # the original output and every assigned symbol and version name.
    with tempfile.TemporaryDirectory(dir=capture.parent) as tmp:
        dest = Path(tmp) / "changed"
        dest.mkdir()
        for blob in capture.iterdir():
            if blob.name != "manifest.json":
                os.link(blob, dest / blob.name)
        manifest = json.loads((capture / "manifest.json").read_bytes())
        script, = (f for f in manifest["files"] if Path(f["path"]).name == name)
        data = (capture / script["sha256"]).read_bytes()
        require(data.count(old) == 1, "expected upstream version chain")
        changed = data.replace(old, new)
        script["sha256"] = hashlib.sha256(changed).hexdigest()
        with (dest / script["sha256"]).open("xb") as blob:
            blob.write(changed)
        record = dest / "manifest.json"
        record.write_text(json.dumps(manifest))
        dest.with_suffix(".pin").write_text(sha256_file(record))
        reason = checks.validate(validator, dest, [], (1, "contradiction:"))
        require("wrong parent of version definition" in reason, reason)
        print("  changed ancestry", reason, flush=True)


def execute(app, work):
    env = {"LD_LIBRARY_PATH": str(work), "LD_BIND_NOW": "1"}
    compressed = subprocess.check_output([app], env=env, input=checks.PAYLOAD, timeout=10)
    require(gzip.decompress(compressed) == checks.PAYLOAD, "invalid gzip stream")
    decoded = subprocess.check_output([app, "-d"], env=env, input=compressed, timeout=10)
    require(decoded == checks.PAYLOAD, "invalid minigzip decode")
    return compressed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "snapshot", "validator", "zlib", "destination"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--full", action="store_true", help="also disable incremental linking for libz")
    args = parser.parse_args()
    args.linker = args.linker.resolve(strict=True)
    args.snapshot = args.snapshot.resolve(strict=True)
    args.destination = args.destination.resolve()
    work = checks.setup(args, "gcc", args.destination, shared=True)
    version_map = sha256_file(work / "zlib.map")
    outputs = []
    after = []
    previous = None
    for stage, strategy in [("cold", None), ("edit", checks.HUFFMAN), ("restore", checks.DEFAULT)]:
        if strategy:
            checks.edit(work / "gzlib.c", checks.DEFAULT if stage == "edit" else checks.HUFFMAN, strategy)
        library = build(args, work, stage, LIB, "zlib.map", version_map, after)
        if previous:
            require(library.name != previous.name, "library edit left image unchanged")
            checks.reject_stale(args.validator, library.parent, previous, after)
        else:
            reject_reparented(args.validator, library.parent, "zlib.map", b"} ZLIB_1.2.0.2;", b"} ZLIB_1.2.0;")
        if not args.full:
            after.append(library.parent)
        app = work / "minigzipsh"
        build(args, work, stage, app.name, LIB, library.name)
        if not previous:
            original = work / "original"
            shutil.copy(app, original)
        compressed = execute(app, work)
        require(execute(original, work) == compressed, "different output with the original client")
        print("  round trip with both clients", len(compressed), "compressed bytes", flush=True)
        outputs.append(compressed)
        previous = library
    require(outputs[0] == outputs[2] != outputs[1], "unexpected compression across the library edit")


if __name__ == "__main__":
    main()
