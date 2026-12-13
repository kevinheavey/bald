#!/usr/bin/env python3
"""Check wasm32 or memory64 links of zlib's Adler-32 implementation with Clang 18 and Node."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import zlib


# Debian zlib_1.3.dfsg+really1.3.1.orig.tar.gz
ZLIB_SHA256 = "60dd315c07f616887caa029408308a018ace66e3d142726a97db164b3b8f69fb"
LENGTHS = (0, 1, 15, 16, 17, 5551, 5552, 5553, 32_768)
NODE = """
const fs = require("node:fs");
const m = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
const {memory, digest} = new WebAssembly.Instance(m).exports;
const data = fs.readFileSync("payload");
new Uint8Array(memory.buffer, 4096, data.length).set(data);
const pointer = process.argv[2] === "wasm64" ? 4096n : 4096;
console.log(JSON.stringify(process.argv.slice(3).map(n => digest(pointer, Number(n)) >>> 0)));
"""


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def run(*cmd):
    env = {k: v for k, v in os.environ.items() if not k.startswith("BALD_")}
    return subprocess.run(cmd, check=True, env=env, text=True, capture_output=True, timeout=60)


def check(args, driver, gc, image, old=None):
    flags = ["--memory64"] if args.memory64 else []
    cmd = [args.validator, *flags, driver, gc, "digest", image, "digest.o", "adler32.o"]
    report = subprocess.run(cmd, text=True, capture_output=True, timeout=30)
    if old:
        require(report.returncode == 1 and report.stderr.startswith("contradiction:") and old in report.stderr,
                f"{cmd}: expected {old}, got {report}")
        print("  stale", report.stderr.strip())
    else:
        require(report.returncode == 0 and report.stdout.startswith("verified "), f"{cmd}: {report}")
        print(image, report.stdout.strip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("zlib", "linker", "validator", "destination"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--memory64", action="store_true", help="use wasm64 for Clang, both linkers and validation")
    args = parser.parse_args()
    arch = "wasm64" if args.memory64 else "wasm32"
    args.linker = args.linker.resolve(strict=True)
    args.validator = args.validator.resolve(strict=True)
    source = args.zlib.read_bytes()
    require(hashlib.sha256(source).hexdigest() == ZLIB_SHA256, "wrong zlib source archive")
    args.destination.mkdir()
    os.chdir(args.destination)
    with tarfile.open(fileobj=io.BytesIO(source)) as archive:
        for name in ("adler32.c", "zutil.h", "zlib.h", "zconf.h"):
            Path(name).write_bytes(archive.extractfile("zlib-1.3.1/" + name).read())
    payload = bytes((i ^ (i >> 7)) & 255 for i in range(max(LENGTHS)))
    Path("payload").write_bytes(payload)

    def exercise(image, seed):
        actual = run("node", "-e", NODE, image, arch, *map(str, LENGTHS))
        expected = [zlib.adler32(payload[:n], seed) for n in LENGTHS]
        require(json.loads(actual.stdout) == expected, f"{image}: wrong checksum")

    cc = ["clang", f"--target={arch}", "-O2", "-ffreestanding", "-DZ_SOLO", "-c"]
    run(*cc, "adler32.c")
    inputs = [f"-m{arch}", "--no-entry", "--export=digest", "digest.o", "adler32.o"]
    bald = [args.linker, "-flavor", "wasm"]
    for i, route in enumerate(["wasm-write", "null-link", "patch-link", "wasm-write", "null-link"]):
        seed = 1 if i < 2 else 17
        if i in (0, 2, 3):
            callee = "adler32_z" if i == 3 else "adler32"
            Path("digest.c").write_text('#include "zlib.h"\nunsigned digest(const unsigned char *p, unsigned n) '
                                        f'{{ return {callee}({seed}, p, n); }}\n')
            run(*cc, "digest.c")
        if i == 0:
            for driver, cmd in [("bald", [*bald, "--no-incremental"]), ("lld", ["wasm-ld"])]:
                for gc in ("gc", "no-gc"):
                    image = f"{driver}-{gc}.wasm"
                    run(*cmd, f"--{gc}-sections", *inputs, "-o", image)
                    check(args, driver, gc, image)
                    exercise(image, seed)
        result = run(*bald, "--incremental", "--cache=cache", "--stats", "--gc-sections", *inputs, "-o", "out.wasm")
        Path(f"{i}.log").write_text(result.stderr)
        require(f"{route}:" in result.stderr, f"expected {route}, got {result.stderr}")
        image = f"{i}.wasm"
        shutil.copyfile("out.wasm", image)
        shutil.copyfile("digest.o", f"{i}.o")
        check(args, "incremental", "gc", image)
        exercise(image, seed)
        if i == 2:
            check(args, "incremental", "gc", "1.wasm", "changed ordinary bytes")
        if i == 3:
            # Both interfaces return identical results here. The old module
            # still calls the wrapper and retains a now-dead function.
            exercise("2.wasm", seed)
            check(args, "incremental", "gc", "2.wasm", "wrong live function count")


if __name__ == "__main__":
    main()
