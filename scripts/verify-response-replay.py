#!/usr/bin/env python3
"""Link with original argv, remove the input, and replay Bald's tar with Bald and a reference linker on Linux."""
import argparse
import os
import subprocess
import tarfile
import tempfile
from pathlib import Path

from elf_facts import facts


def run(command, cwd, *, data=None):
    env = dict(os.environ, BALD_CACHE="0", BALD_INCREMENTAL="0")
    for key in ("LINK", "_LINK_", "LLD_REPRODUCE"):
        env.pop(key, None)
    subprocess.run(command, cwd=cwd, input=data, env=env, check=True, timeout=30)


def check(directory, flavor, root):
    pe = flavor == "lld-link"
    program = [directory / ("bald-pe" if pe else "bald-elf"), "--flavor", flavor]
    source = root / "original"
    source.mkdir(parents=True)
    obj = "input with spaces.obj" if pe else 'input "with" space.o'
    target = "x86_64-pc-windows-msvc" if pe else "x86_64-linux-gnu"
    run(["clang", "-target", target, "-xc", "-c", "-", "-o", obj], source, data=b"int entry(void){return 79;}")
    soname = 'two words "quoted"\n\t`$' + '\\' * 17 + '"' + '\\' * 32
    output = "linked image.dll" if pe else "linked image.so"
    args = (["/dll", "/noentry", "/export:entry", "/nodefaultlib", "/timestamp:0", "/out:" + output]
            if pe else ["-shared", "-soname", soname, "-o", output])
    run([flavor, *args, obj], source)
    reference = (source / output).read_bytes()
    (source / output).unlink()
    run([*program, *args, "/reproduce:link.tar" if pe else "--reproduce=link.tar", obj], source)
    original = (source / output).read_bytes()
    if not pe:
        assert "SONAME=" + soname in facts(source / output)["dynamic"]
    with tarfile.open(source / "link.tar") as tar:
        tar.extractall(root, filter="data")
    (source / obj).unlink()
    archive = root / "link"
    run([*program, "@response.txt"], archive)
    assert (archive / output).read_bytes() == original, f"{flavor}: Bald replay differs from direct argv"
    response = (archive / "response.txt").read_bytes()
    if not pe:
        # The tar already contains relative inputs. GNU ld and older LLD do
        # not support the newer LLD --chroot option Bald prepends to ELF tars.
        prefix = b'"--chroot"\n"."\n'
        assert response.startswith(prefix)
        response = response[len(prefix):]
    (archive / "reference.rsp").write_bytes(response)
    (archive / output).unlink()
    run([flavor, "@reference.rsp"], archive)
    assert (archive / output).read_bytes() == reference, f"{flavor}: reference replay differs from direct argv"
    print(f"{flavor}: Bald and reference reproduced their direct outputs")


def native_bom(directory, root):
    root.mkdir()
    obj = b"input-\xff.o"
    run(["clang", "-target", "x86_64-linux-gnu", "-xc", "-c", "-", "-o", obj], root, data=b"int value;")
    (root / "native.rsp").write_bytes(b"\xef\xbb\xbf-r " + obj)
    for index, program in enumerate([["ld.lld"], [directory / "bald-elf", "--flavor", "ld.lld"]]):
        direct, replay = [root / f"{index}-{name}.o" for name in ("direct", "replay")]
        run([*program, "-r", obj, "-o", direct], root)
        run([*program, "@native.rsp", "-o", replay], root)
        assert direct.read_bytes() == replay.read_bytes()
    print("UTF-8 BOM and native filename: direct and replayed outputs match")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing bald-elf and bald-pe")
    directory = parser.parse_args().directory.resolve()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for driver in ("ld.bfd", "ld.lld", "lld-link"):
            check(directory, driver, root / driver)
        if os.name == "posix":
            native_bom(directory, root / "bom")


if __name__ == "__main__":
    main()
