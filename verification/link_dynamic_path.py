"""Check the Lean writer's RUNPATH strings against glibc and the path search proof."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from link_dynamic import sections
from link_reference_tools import assemble, require, run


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


def mutations(ref, out, args, without_path):
    original = Path(out).read_bytes()
    table = sections(original)
    pos, size = table[".dynamic"]
    [row] = [p for p in range(pos, pos+size, 16) if struct.unpack_from("<Q", original, p) == (29,)]
    # Both a legacy tag and a bad string offset must be distinguishable
    # from an omitted RUNPATH, even if the call still resolves.
    for field, value in [(row, 15), (row+8, table[".dynstr"][1])]:
        image = bytearray(original)
        struct.pack_into("<Q", image, field, value)
        Path("damaged").write_bytes(image)
        run(ref, "--check", "damaged", *args, failure="dynamic publication differs")
        run(ref, "--compare-plt", "damaged", *without_path, failure="dynamic search paths differ")


def check(directory, ref, tools, case):
    missing = case == "missing"
    override = case == "override"
    lib = Path("lib")
    env = Path("env")
    lib.mkdir()
    env.mkdir()
    for target, answer in [(lib, 42), (env, 73)]:
        obj = function("dyn_path_step", f"mov ${answer},%eax\nret")
        run(ref, "-o", target / LEAF, "-shared", "-soname", LEAF, "--version", "STEP_1", obj)
    # Only the requesting object can supply a RUNPATH for this edge.
    middle = function("dyn_path_read", "jmp dyn_path_step@PLT")
    paths = [] if missing else ["-rpath", "${ORIGIN}"]
    run(ref, "-o", lib / WRAPPER, "-z", "now", *paths, "-shared", "-soname", WRAPPER,
        middle, lib / LEAF)
    probe = function("dyn_path_probe", "jmp dyn_path_read@PLT")
    start = function("_start", "call dyn_path_read@PLT\nmov %eax,%edi\nmov $60,%eax\nsyscall")
    shared = ["-shared", "-soname", "main.so", probe, lib / WRAPPER]
    pie = ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", start, lib / WRAPPER]
    # DynSearchReplay checks the eagerly relocated dlmopen group.
    # The executable exercises both lazy and forced immediate binding.
    for out, flags, mode in [("main.so", shared, ["-z", "now"]), ("app", pie, [])]:
        inputs = [*flags, "--runtime", lib / LEAF]
        args = [*mode, "-rpath", SEARCH, *inputs]
        run(ref, "-o", out, *args)
        run(ref, "--check", out, *args)
        changed = [*mode, "-rpath", "$ORIGIN/env", *inputs]
        run(ref, "--check", out, *changed, failure="dynamic publication differs")
        run(ref, "--compare-plt", out, *changed, failure="dynamic search paths differ")
        if case == "direct":
            mutations(ref, out, args, [*mode, *inputs])
            for tool in tools:
                run(tool, "-o", "other", "--enable-new-dtags", "-rpath", SEARCH, "-rpath-link", lib, *flags)
                run(ref, "--compare-plt", "other", *args)
    run(ref, "-o", "bad", "-rpath", "", *pie, failure="invalid RUNPATH")
    require(not Path("bad").exists(), "published an empty search path")

    config = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    if override:
        config["LD_LIBRARY_PATH"] = str(env.resolve())
    value = {"missing": 0, "override": 73, "direct": 42}[case]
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
        for case in ["direct", "override", "missing"]:
            directory = Path(tmp).resolve() / case
            directory.mkdir()
            with chdir(directory):
                manifests.append(check(directory, ref, tools, case))
        run("lean", "-DwarningAsError=true", "--run", HERE / "DynSearchReplay.lean", *manifests)
    print("Lean RUNPATH matched glibc on ORIGIN, environment precedence and direct-only search")


if __name__ == "__main__":
    main()
