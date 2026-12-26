"""Measure a native capture checker on distinct objects with large non-loaded sections."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time


def save(folder, path):
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    path.rename(folder/digest)
    return digest


def generate(folder, build, count, mib):
    driver = Path("/usr/bin/ld.bfd")
    names = []
    for i in range(count):
        name = f"part{i}.o"
        start = ".globl _start\n_start: ret\n" if i == 0 else ""
        source = f'{start}.long {i}\n.section .debug_info,"",@progbits\n.zero {mib*1024*1024}\n'
        subprocess.run(["as", "-o", name, "-"], input=source, text=True, cwd=build, check=True)
        names.append(name)
    args = ["-s", "-o", "program", *names]
    subprocess.run([driver, *args], cwd=build, check=True)
    manifest = {
        "version": 2, "driver": str(driver), "driver_sha256": hashlib.sha256(driver.read_bytes()).hexdigest(),
        "record": {"cwd": str(build), "argv": args, "environment": {}},
        "files": [{"path": str(build/name), "sha256": save(folder, build/name)} for name in names],
        "output_sha256": save(folder, build/"program"),
    }
    data = json.dumps(manifest).encode()
    (folder/"manifest.json").write_bytes(data)
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--objects", type=int, default=128)
    parser.add_argument("--mib", type=int, default=4)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        with tempfile.TemporaryDirectory() as build:
            pin = generate(root, Path(build), options.objects, options.mib)
        # wait4 reports this child alone, independent of the assembler and linker.
        checker = str(options.checker.resolve())
        args = [checker, "--json", "--replay-capture", str(root), pin]
        with tempfile.TemporaryFile() as output:
            start = time.monotonic()
            pid = os.posix_spawn(checker, args, os.environ, file_actions=[(os.POSIX_SPAWN_DUP2, output.fileno(), 1)])
            _, status, usage = os.wait4(pid, 0)
            elapsed = time.monotonic() - start
            output.seek(0)
            data = output.read()
        if status:
            raise RuntimeError((os.waitstatus_to_exitcode(status), data))
        record = json.loads(data)
        totals = record["verified_totals"]
        if record["status"] != "verified" or totals["selected_inputs"] != options.objects:
            raise RuntimeError(record)
        print(totals)
        print(f"{elapsed:.2f} s, {usage.ru_maxrss} KiB checker peak RSS on Linux")


if __name__ == "__main__":
    main()
