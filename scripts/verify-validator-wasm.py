#!/usr/bin/env python3
"""Check wasm32 or memory64 links of zlib's Adler-32 implementation with Clang 18 and Node."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess

from validator_adler import LENGTHS, checksums, prepare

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


def check(args, driver, gc, image, old=None, *, quiet=False):
    flags = ["--memory64"] if args.memory64 else []
    cmd = [args.validator, *flags, driver, gc, "digest", image, "digest.o", "adler32.o"]
    report = subprocess.run(cmd, text=True, capture_output=True, timeout=30)
    if old:
        require(report.returncode == 1 and report.stderr.startswith("contradiction:") and old in report.stderr,
                f"{cmd}: expected {old}, got {report}")
        line = f"  stale {report.stderr.strip()}"
    else:
        require(report.returncode == 0 and report.stdout.startswith("verified "), f"{cmd}: {report}")
        line = f"{image} {report.stdout.strip()}"
    if not quiet:
        print(line, flush=True)
    return line


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("zlib", "linker", "validator", "destination"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--memory64", action="store_true", help="use wasm64 for Clang, both linkers and validation")
    args = parser.parse_args()
    arch = "wasm64" if args.memory64 else "wasm32"
    args.linker = args.linker.resolve(strict=True)
    args.validator = args.validator.resolve(strict=True)
    prepare(args.zlib, args.destination)
    os.chdir(args.destination)

    def exercise(image, seed):
        actual = run("node", "-e", NODE, image, arch, *map(str, LENGTHS))
        require(json.loads(actual.stdout) == checksums(seed), f"{image}: wrong checksum")

    cc = ["clang", f"--target={arch}", "-O2", "-ffreestanding", "-DZ_SOLO", "-c"]
    run(*cc, "adler32.c")
    inputs = [f"-m{arch}", "--no-entry", "--export=digest", "digest.o", "adler32.o"]
    bald = [args.linker, "-flavor", "wasm"]
    with ThreadPoolExecutor(max_workers=4) as pool:
        for i, route in enumerate(["wasm-write", "null-link", "patch-link", "wasm-write", "null-link"]):
            seed = 1 if i < 2 else 17
            if i in (0, 2, 3):
                callee = "adler32_z" if i == 3 else "adler32"
                Path("digest.c").write_text('#include "zlib.h"\nunsigned digest(const unsigned char *p, unsigned n) '
                                            f'{{ return {callee}({seed}, p, n); }}\n')
                run(*cc, "digest.c")
            if i == 0:
                def run_cold(driver, cmd, gc):
                    image = f"{driver}-{gc}.wasm"
                    run(*cmd, f"--{gc}-sections", *inputs, "-o", image)
                    line = check(args, driver, gc, image, quiet=True)
                    exercise(image, seed)
                    return line

                cold_tasks = [
                    (driver, cmd, gc)
                    for driver, cmd in [("bald", [*bald, "--no-incremental"]), ("lld", ["wasm-ld"])]
                    for gc in ("gc", "no-gc")
                ]
                cold_futures = [pool.submit(run_cold, driver, cmd, gc) for driver, cmd, gc in cold_tasks]
                for future in cold_futures:
                    print(future.result(), flush=True)
            result = run(*bald, "--incremental", "--cache=cache", "--stats", "--gc-sections", *inputs, "-o", "out.wasm")
            Path(f"{i}.log").write_text(result.stderr)
            require(f"{route}:" in result.stderr, f"expected {route}, got {result.stderr}")
            image = f"{i}.wasm"
            shutil.copyfile("out.wasm", image)
            shutil.copyfile("digest.o", f"{i}.o")
            f_check = pool.submit(check, args, "incremental", "gc", image, quiet=True)
            f_exec = pool.submit(exercise, image, seed)
            f_extra_exec = None
            f_stale = None
            if i == 2:
                f_stale = pool.submit(check, args, "incremental", "gc", "1.wasm", "changed ordinary bytes", quiet=True)
            if i == 3:
                # Both interfaces return identical results here. The old module
                # still calls the wrapper and retains a now-dead function.
                f_extra_exec = pool.submit(exercise, "2.wasm", seed)
                f_stale = pool.submit(check, args, "incremental", "gc", "2.wasm", "wrong live function count", quiet=True)
            print(f_check.result(), flush=True)
            f_exec.result()
            if f_extra_exec is not None:
                f_extra_exec.result()
            if f_stale is not None:
                print(f_stale.result(), flush=True)


if __name__ == "__main__":
    main()
