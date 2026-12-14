#!/usr/bin/env python3
"""Change a ThinLTO import in zlib minigzip and verify three frozen GNU links."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from script_support import load_script, save_json, sha256_file
from static_elf_verification import require

zlib = load_script("verify-validator-minigzip.py")
TRANSCRIPT = "app.resolution.txt"
IMPORTS = "strategy.o.3.import.bc"
BACKEND = "app.lto.o1"
SIDECARS = [TRANSCRIPT, BACKEND, "app.lto.o2", "app.lto.o3",
            IMPORTS, "fixed.o.3.import.bc", "huffman.o.3.import.bc"]


def build(args, temp):
    # Keep zlib's ordinary objects native. Extract the gzip stream's initial
    # compression strategy and choose its implementation in a second module.
    root = temp / "build"
    work = zlib.setup(args, "clang", root)
    zlib.edit(work / "gzlib.c", zlib.DEFAULT,
              "extern int strategy(void); state->strategy = strategy();")
    shim = root / "shim" / "ld.bfd"
    shim.write_text('#!/bin/sh\nexec "$CAPTURE" run "$DEST" "$DRIVER" "$@" >pin\n')
    env = zlib.environment()
    subprocess.run(["make", "-s", "-j2", "minigzip.o", "libz.a"], env=env, cwd=work, check=True, timeout=120)
    # Link the native objects directly. The archive supplies the build order
    # only. Native archive extraction is outside the LTO profile.
    members = subprocess.check_output(["ar", "t", "libz.a"], cwd=work, text=True, timeout=30).split()
    units = ["strategy.o", "fixed.o", "huffman.o"]
    for name, option in [("fixed", "Z_FIXED"), ("huffman", "Z_HUFFMAN_ONLY")]:
        (work / f"{name}.c").write_text(f'#include "zlib.h"\nint {name}(void) {{return {option};}}\n')
    compile_ir = ["clang", "-O2", "-flto=thin", "-c"]
    subprocess.run([*compile_ir, "fixed.c", "huffman.c"], env=env, cwd=work, check=True, timeout=30)
    if "BALD_LLVM_PLUGIN" in os.environ:
        env["BALD_LLVM_PLUGIN"] = os.environ["BALD_LLVM_PLUGIN"]
    driver = root / "ld.bfd"
    results = []
    for stage, policy in [("cold", "fixed"), ("edit", "huffman"), ("restore", "fixed")]:
        (work / "strategy.c").write_text(
            f"extern int {policy}(void); int strategy(void) {{return {policy}();}}\n")
        subprocess.run([*compile_ir, "strategy.c"], cwd=work, env=env, check=True, timeout=30)
        # Reuse paths and command line, but no backend files or old images.
        link = temp / "link"
        link.mkdir()
        inputs = ["minigzip.o", *members, *units]
        for obj in inputs:
            os.link(work / obj, link / obj)
        dest = args.destination / stage
        subprocess.run(["clang", "-B", shim.parent, "-fuse-ld=bfd", "-flto=thin", "-pie",
                        "-Wl,--no-incremental,--no-fork,--save-temps,--build-id=0x1234abcd",
                        *inputs, "-o", "app"], cwd=link, check=True, timeout=120,
                       env=dict(env, CAPTURE=str(args.capture), DEST=str(dest), DRIVER=str(driver)))
        pin = (link / "pin").read_text().strip()
        require(pin == sha256_file(dest / "manifest.json"), "unsealed compiler link")
        manifest = json.loads((dest / "manifest.json").read_bytes())
        require(manifest["output_sha256"] == sha256_file(link / "app"), "wrong application")
        compressed = subprocess.check_output([link / "app"], input=zlib.PAYLOAD, env={}, timeout=10)
        require(gzip.decompress(compressed) == zlib.PAYLOAD, "invalid gzip stream")
        decoded = subprocess.check_output([link / "app", "-d"], input=compressed, env={}, timeout=10)
        require(decoded == zlib.PAYLOAD, "minigzip round trip failed")
        results.append(dict(stage=stage, policy=policy, pin=pin,
                            compressed_sha256=hashlib.sha256(compressed).hexdigest()))
        shutil.rmtree(link)
    return results


def replay(capture, directory, pin, reason=None):
    run = subprocess.run([capture, "replay", directory, pin], capture_output=True, text=True, timeout=120)
    if reason:
        require(run.returncode == 1 and "Contradiction(" in run.stderr and reason in run.stderr,
                f"expected contradiction for {reason}, got {run.stdout} {run.stderr}")
        return run.stderr.strip()
    require(run.returncode == 0 and run.stdout.startswith("verified 4 LLVM decisions, 1 imported "),
            f"{directory}: {run.stdout} {run.stderr}")
    return run.stdout.strip()


def file_entry(manifest, name):
    entry, = (f for f in manifest["files"] if Path(f["path"]).name == name)
    return entry


def unchanged_inputs(manifest):
    # The capture binds auxiliary outputs in producer order. Ignore only
    # these outputs, the executable and the edited policy input.
    manifest.pop("output_sha256")
    sidecars = manifest["files"][-len(SIDECARS):]
    require([Path(f["path"]).name for f in sidecars] == SIDECARS, "unexpected compiler output order")
    del manifest["files"][-len(SIDECARS):]
    file_entry(manifest, "strategy.o")["sha256"] = None
    return manifest


def stale(args, name, reason):
    # Reseal the valid cold sidecar into the edited link. A digest mismatch
    # cannot masquerade as detection by the semantic checks.
    current = args.destination / "edit"
    cold = args.destination / "cold"
    previous = json.loads((cold / "manifest.json").read_bytes())
    manifest = json.loads((current / "manifest.json").read_bytes())
    old = file_entry(previous, name)["sha256"]
    new = file_entry(manifest, name)
    require(new["sha256"] != old, f"unchanged sidecar {name}")
    new["sha256"] = old
    with tempfile.TemporaryDirectory(dir=args.destination) as tmp:
        dest = Path(tmp)
        for blob in current.iterdir():
            if blob.name != "manifest.json":
                os.link(blob, dest / blob.name)
        os.link(cold / old, dest / old)
        record = dest / "manifest.json"
        save_json(record, manifest)
        return replay(args.capture, dest, sha256_file(record), reason)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "capture", "zlib", "destination"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    args = parser.parse_args()
    args.linker = args.linker.resolve(strict=True)
    args.capture = args.capture.resolve(strict=True)
    args.destination = args.destination.resolve()
    args.destination.mkdir()
    with tempfile.TemporaryDirectory(dir=args.destination) as temp:
        stages = build(args, Path(temp))
    inputs = []
    for stage in stages:
        dest = args.destination / stage["stage"]
        stage["validation"] = replay(args.capture, dest, stage["pin"])
        manifest = json.loads((dest / "manifest.json").read_bytes())
        stage["image_sha256"] = manifest["output_sha256"]
        stage["sha256"] = {name: file_entry(manifest, name)["sha256"]
                           for name in ["strategy.o", *SIDECARS]}
        inputs.append(unchanged_inputs(manifest))
        transcript = (dest / stage["sha256"][TRANSCRIPT]).read_text()
        require(f'-r=strategy.o,{stage["policy"]},l' in transcript.splitlines(), "wrong cross-unit reference")
        print(stage["stage"], stage["policy"], stage["validation"], flush=True)
    cold, edit, restored = stages
    require(inputs[0] == inputs[1] == inputs[2], "unexpected build input or command change")
    require(cold["sha256"]["strategy.o"] != edit["sha256"]["strategy.o"] and
            cold["image_sha256"] != edit["image_sha256"], "expected changed IR and application")
    require(cold["pin"] == restored["pin"], "restored build differs from initial capture")
    require(cold["compressed_sha256"] == restored["compressed_sha256"] != edit["compressed_sha256"],
            "compression behavior did not change and return")
    controls = {}
    for file, why in [(TRANSCRIPT, "wrong plugin resolution"), (IMPORTS, "unrelated post-import symbol"),
                      (BACKEND, "unrelocated byte")]:
        controls[file] = stale(args, file, why)
        print("stale", file, controls[file], flush=True)
    save_json(args.destination / "results.json",
              dict(zlib_sha256=zlib.ZLIB_SHA256, linker_sha256=sha256_file(args.linker),
                   capture_sha256=sha256_file(args.capture), stages=stages, controls=controls))


if __name__ == "__main__":
    main()
