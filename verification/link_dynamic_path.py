"""Check the Lean writer's RPATH and RUNPATH strings against glibc and the path search proof."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from link_dynamic import sections
from link_reference_tools import assemble, compare_file, require, run, versioned


HERE = Path(__file__).resolve().parent
SEARCH = "$ORIGIN/absent:$ORIGIN/lib"
# Use the existing dlmopen observer's entry point and missing-library name.
LEAF = "bald_search_b.so"
WRAPPER = "bald_search_a.so"


def function(label, body):
    return assemble(label, f"""
.text
.globl {label}
.type {label},@function
{label}: {body}
.size {label},.-{label}
""")


def mutations(ref, out, args, without_path, legacy):
    original = Path(out).read_bytes()
    table = sections(original)
    pos, size = table[".dynamic"]
    tag = 15 if legacy else 29
    [row] = [p for p in range(pos, pos+size, 16) if struct.unpack_from("<Q", original, p) == (tag,)]
    # Both a changed tag and a bad string offset must be distinguishable
    # from an omitted path, even if the call still resolves.
    for field, value in [(row, 29 if legacy else 15), (row+8, table[".dynstr"][1])]:
        image = bytearray(original)
        struct.pack_into("<Q", image, field, value)
        Path("damaged").write_bytes(image)
        for options in [args, without_path]:
            compare_file(ref, "damaged", *options, failure="dynamic search paths differ")


def check(directory, ref, tools, case):
    missing = case == "missing"
    override = case in {"override", "priority", "child"}
    legacy = case in {"inherited", "priority", "child"}
    option = "--disable-new-dtags" if legacy else "--enable-new-dtags"
    opposite = "--enable-new-dtags" if legacy else "--disable-new-dtags"
    lib = Path("lib")
    env = Path("env")
    lib.mkdir()
    env.mkdir()
    for target, answer in [(lib, 42), (env, 73)]:
        obj = function("dyn_path_step", f"mov ${answer},%eax\nret")
        run(ref, "-o", target / LEAF, "-shared", "-soname", LEAF, versioned("STEP_1"), obj)
    # A child without a path can inherit an ancestor's RPATH.
    middle = function("dyn_path_read", "jmp dyn_path_step@PLT")
    paths = [] if case in {"missing", "inherited", "priority"} else ["-rpath", "${ORIGIN}"]
    run(ref, "-o", lib / WRAPPER, "-z", "now", *paths, "-shared", "-soname", WRAPPER,
        middle, lib / LEAF)
    probe = function("dyn_path_probe", "jmp dyn_path_read@PLT")
    start = function("_start", "call dyn_path_read@PLT\nmov %eax,%edi\nmov $60,%eax\nsyscall")
    shared = ["-shared", "-soname", "main.so", probe, lib / WRAPPER]
    pie = ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", start, lib / WRAPPER]
    # DynSearchReplay checks the eagerly relocated dlmopen group.
    # The executable exercises both lazy and forced immediate binding.
    for out, flags, mode in [("main.so", shared, ["-z", "now"]), ("app", pie, [])]:
        linked = ["-rpath-link", lib, *flags]
        ours = [*mode, option, "-rpath", SEARCH, *linked]
        args = [*mode, opposite, "-rpath", SEARCH, *linked, option]
        run(ref, "-o", out, *args)
        compare_file(ref, out, *args)
        compare_file(ref, out, *ours)
        compare_file(ref, out, *ours, opposite, failure="dynamic search paths differ")
        compare_file(ref, out, *mode, option, "-rpath", "$ORIGIN/env", *linked, failure="dynamic search paths differ")
        if case in {"direct", "inherited"}:
            mutations(ref, out, args, [*mode, option, *linked], legacy)
            for tool in tools:
                run(tool, "-o", "other", *mode, option, "-rpath", SEARCH, "-rpath-link", lib, *flags)
                compare_file(ref, "other", *ours)
            for tool in ["ld.bfd", "ld.lld"]:
                first, second = SEARCH.split(":")
                paths = ["-rpath", first, "--rpath", second, "-rpath", first]
                run(tool, "-o", "other", *mode, option, *paths, "-rpath-link", lib, *flags)
                compare_file(ref, "other", "--flavor", tool, *mode, option, *paths, *linked)
    for tool in [ref, "ld.bfd"]:
        run(tool, "-o", "empty", "-rpath", "", "-rpath-link", lib, *pie)
        require("runpath: []" in run("readelf", "-dW", "empty"), "lost an empty search path")
        compare_file(ref, "empty", "-rpath", "", "-rpath-link", lib, *pie)
        compare_file(ref, "empty", "-rpath-link", lib, *pie, failure="dynamic search paths differ")
    for tool in [[ref, "--flavor", "ld.lld"], ["ld.lld"]]:
        run(*tool, "-o", "empty", "-rpath", "", "-rpath-link", lib, *pie)
        require("runpath" not in run("readelf", "-dW", "empty"), "LLD writes no empty search path")
        compare_file(ref, "empty", "--flavor", "ld.lld", "-rpath", "", "-rpath-link", lib, *pie)

    config = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    if override:
        config["LD_LIBRARY_PATH"] = str(env.resolve())
    value = 0 if missing else 73 if case in {"override", "child"} else 42
    for mode in [{}, {"LD_BIND_NOW": "1"}]:
        p = subprocess.run([directory / "app"], cwd=directory.parent, env={**config, **mode},
                           capture_output=True, text=True, timeout=5)
        if missing:
            require(p.returncode == 127 and LEAF + ": cannot open" in p.stderr, p)
        else:
            require((p.returncode, p.stdout, p.stderr) == (value, "", ""), p)
    # Capture the actual link map and every PLT word for DynSearchReplay.
    subprocess.run([sys.executable, HERE / "dyn_search.py", "--capture", directory / "main.so",
                    config.get("LD_LIBRARY_PATH", "-"), str(value)], env=config, check=True, timeout=10)
    return directory / "manifest"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as tmp:
        manifests = []
        for case in ["direct", "override", "missing", "inherited", "priority", "child"]:
            directory = Path(tmp).resolve() / case
            directory.mkdir()
            with chdir(directory):
                manifests.append(check(directory, ref, tools, case))
        run("lean", "-DwarningAsError=true", "--run", HERE / "DynSearchReplay.lean", *manifests)
    print("Lean RPATH and RUNPATH matched glibc on ORIGIN, precedence, inheritance and child overrides")


if __name__ == "__main__":
    main()
