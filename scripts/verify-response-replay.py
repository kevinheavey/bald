#!/usr/bin/env python3
"""Link with original argv, remove the input, and replay Bald's tar with Bald and a reference linker on Linux.

Then replay `replay.txt` for links whose layout came from debug information or
the environment rather than the command line."""
import argparse
import os
import shlex
import subprocess
import tarfile
import tempfile
from pathlib import Path

from elf_facts import facts


# Variables that choose a link's layout or defaults without appearing on its
# command line. A replay runs without them.
AMBIENT = ("LINK", "_LINK_", "LLD_REPRODUCE", "BALD_INCREMENTAL", "COLLECT_GCC_OPTIONS")


def run(command, cwd, *, data=None, layout="0", extra=None):
    """Run with the cache off and no ambient settings. `layout` pins
    BALD_INCREMENTAL (None leaves the layout to the link's defaults);
    `extra` adds variables for this command only."""
    env = {key: value for key, value in os.environ.items() if key not in AMBIENT}
    env["BALD_CACHE"] = "0"
    if layout is not None:
        env["BALD_INCREMENTAL"] = layout
    env.update(extra or {})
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


def replay_command(directory, archive):
    """The first line of `replay.txt`, its program found in `directory`."""
    words = shlex.split((archive / "replay.txt").read_text().splitlines()[0])
    return [directory / words[0], *words[1:]]


# Debug information and environment-only settings each choose a layout the
# replay must reproduce from the archive alone: the debug probe under the
# replay's --chroot, and `replay.txt` naming the layout the original took.
LAYOUT_CASES = (
    ("no debug information", False, {}),
    ("debug information", True, {}),
    ("BALD_INCREMENTAL=0", True, {"BALD_INCREMENTAL": "0"}),
    ("BALD_INCREMENTAL=1", False, {"BALD_INCREMENTAL": "1"}),
    ("GCC LTO in COLLECT_GCC_OPTIONS", True, {"COLLECT_GCC_OPTIONS": "'-O2' '-flto'"}),
)


def layouts(directory, root):
    """Replay `replay.txt` without the original's environment: the image
    must match whatever chose the original's layout."""
    programs = [("bald-elf", flavor, "x86_64-linux-gnu", ["-o", "image"]) for flavor in ("ld.bfd", "ld.lld")]
    if (directory / "bald-wasm").is_file():
        programs.append(("bald-wasm", "wasm-ld", "wasm32", ["--no-entry", "--export-all", "-o", "image"]))
    for program, flavor, target, args in programs:
        for name, debug, extra in LAYOUT_CASES:
            source = root / f"{flavor}-{len(list(root.glob(flavor + '-*')))}"
            source.mkdir(parents=True)
            code = b"int foo(void){return 1;}\nvoid _start(void){foo();}\n"
            if target == "wasm32":
                code = b"int foo(void){return 1;}\nint main(void){return foo();}\n"
            flags = ["-g"] if debug else []
            run(["clang", "-target", target, *flags, "-xc", "-c", "-", "-o", "input.o"], source, data=code)
            link = [directory / program, "--flavor", flavor, "input.o", *args, "--reproduce=link.tar"]
            run(link, source, layout=None, extra=extra)
            with tarfile.open(source / "link.tar") as tar:
                tar.extractall(source / "replay", filter="data")
            archive = source / "replay" / "link"
            run(replay_command(directory, archive), archive, layout=None)
            same = (archive / "image").read_bytes() == (source / "image").read_bytes()
            assert same, f"{flavor}, {name}: the replay of replay.txt differs from the original image"
        print(f"{flavor}: replay.txt reproduced every layout choice")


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
        layouts(directory, root / "layouts")
        if os.name == "posix":
            native_bom(directory, root / "bom")


if __name__ == "__main__":
    main()
