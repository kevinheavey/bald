"""Check DT_NEEDED order and physical imports under GNU and LLD retention rules."""

import argparse
from contextlib import chdir
from pathlib import Path
import subprocess
import sys
import tempfile

from link_dynamic_objects import compile_c, link
from link_dynamic_scope import execute
from link_libc import INTERP
from link_reference_tools import assemble, compare_file, hosted, require, run, versioned


CHECK = """
import ctypes as c
import sys
lib = c.CDLL(sys.argv[1])
for var in sys.argv[2:]:
    ptr = c.POINTER(c.c_long).in_dll(lib, var)
    print(ptr[0] if ptr else None)
"""

# Inputs, expected direct SONAMEs, and values reached through the resulting pointers.
CASES = [
    ("pick.o number.so more.so", "number.so", {"picked": 21}),
    ("pick.o more.so number.so", "more.so", {"picked": 10}),
    ("pick.o number.so late.o more.so", "number.so more.so", {"picked": 21, "later": 12}),
    ("pick.o number.so --no-as-needed more.so", "number.so more.so", {"picked": 21}),
    ("weak.o more.so", "", {"maybe": None}),
    ("weak.o more.so --no-as-needed number.so", "number.so", {"maybe": 21}),
    ("weak.o late.o more.so number.so", "more.so", {"maybe": 10, "later": 12}),
    ("pick.o regular.o number.so more.so", "", {"picked": 31}),
    ("empty.o more.so pick.o more.so", "more.so", {"picked": 10}),
    ("explicit.o number.so more.so", "more.so", {"old": 12}),
]


def needed(out):
    tags = run("readelf", "-Wd", out)
    return [r.split("[")[1].split("]")[0] for r in tags.splitlines() if "(NEEDED)" in r]


def inputs(ref):
    for file, text in [
        ("pick", "extern long chosen_value; long *picked=&chosen_value;"),
        ("regular", "long chosen_value=31;"),
        ("empty", "long unused=30;"),
        ("late", "extern long another_value; long *later=&another_value;"),
        ("weak", "extern long chosen_value __attribute__((weak)); long *maybe=&chosen_value;"),
        ("explicit", 'extern long v; __asm__(".symver v,chosen_value@OLD"); long *old=&v;'),
        ("number", "long chosen_value=21;"),
        ("more", 'long chosen_value=10, another_value=12; '
                 '__asm__(".symver another_value,chosen_value@OLD");'),
    ]:
        compile_c("gcc", file+".o", text)
    for name in ["number", "more"]:
        path = name+".so"
        script = versioned("CURRENT")
        if name == "more":
            Path("more.map").write_text("OLD {}; CURRENT { global: *; };\n")
            script = "--version-script=more.map"
        link(ref, path, ["-shared", "-soname", path, script, name+".o"])


def shared(ref, bald, flavor):
    tools = [("lean", [ref, "--flavor", flavor]), ("system", [flavor])]
    if bald:
        tools.append(("bald", [bald, "--flavor", flavor]))
    options = ["-rpath", "$ORIGIN", "-shared", "-soname", "selected.so", "--as-needed"]
    gnu = flavor == "ld.bfd"
    order = ("empty.o more.so pick.o number.so", "number.so" if gnu else "more.so",
             {"picked": 21 if gnu else 10})
    for i, (files, retained, values) in enumerate([order, *CASES]):
        args = [*options, *files.split()]
        for name, (tool, *mode) in tools:
            out = Path(f"{flavor}-{i}-{name}.so").resolve()
            run(tool, *mode, "-o", out, *args)
            if tool == ref:
                compare_file(ref, out, *mode, *args)
            names = needed(out)
            require(names == retained.split(), (flavor, i, name, files, names, retained))
            actual = run("env", "-i", sys.executable, "-c", CHECK, out, *values)
            require(actual.splitlines() == list(map(str, values.values())), (flavor, i, name, actual))
            if i == 0:
                # The alternate is a valid shared object, with the wrong
                # retained dependency for the other policy.
                other = "ld.lld" if gnu else "ld.bfd"
                compare_file(ref, out, "--flavor", other, *args, failure="different libraries")
    # A dropped occurrence cannot satisfy a later regular import in GNU mode.
    if gnu:
        run(ref, "-o", "bad", "-z", "defs", *options, "empty.o", "number.so", "pick.o",
            failure="undefined reference to `chosen_value'")
        require(not Path("bad").exists(), "revived a previously discarded library")


def collected(ref, bald, flavor):
    # Both references have the same base name. Only the nondefault
    # version survives. GNU has already retained its earlier provider.
    obj = assemble("collect", """
.symver dead,chosen_value@CURRENT
.symver old,chosen_value@OLD
.section .data.dead,"aw"
.quad dead
.section .data.root,"aw"
.globl anchor
.type anchor,@object
anchor: .quad old
.size anchor,.-anchor
""")
    tools = [[ref, "--flavor", flavor], [flavor]]
    if bald:
        tools.append([bald, "--flavor", flavor])
    for gc in [False, True]:
        flags = ["--no-gc-sections", "--gc-sections"]
        args = [*(flags if gc else reversed(flags)), "-rpath", "$ORIGIN", "-shared", "-soname",
                "sweep.so", "--as-needed", obj, "number.so", "more.so"]
        keep = ["more.so"] if gc and flavor == "ld.lld" else ["number.so", "more.so"]
        for i, tool in enumerate(tools):
            out = Path(f"collect-{flavor}-{gc}-{i}.so").resolve()
            run(*tool, "-o", out, *args)
            if tool[0] == ref:
                compare_file(ref, out, "--flavor", flavor, *args)
            require(needed(out) == keep, (out, needed(out)))
            rows = run("readelf", "-Wr", out)
            require(("chosen_value@CURRENT" in rows) == (not gc) and "chosen_value@OLD" in rows, rows)
            value = run("env", "-i", sys.executable, "-c", CHECK, out, "anchor")
            require(value.strip() == "12", (out, value))


def indirect(ref):
    compile_c("gcc", "wrapper.o", "extern long chosen_value; long answer(void){return 2*chosen_value;}")
    link(ref, "wrapper.so", ["-rpath", "$ORIGIN", "-shared", "-soname", "wrapper.so",
                             "wrapper.o", "number.so"])
    compile_c("gcc", "main.o", "extern long answer(void); int main(void){return answer();}")
    args = hosted("-rpath", "$ORIGIN", "--as-needed", "main.o", "more.so", "wrapper.so", "number.so")
    out = Path("app").resolve()
    link(ref, out, args)
    require(needed(out) == ["wrapper.so", "libc.so.6"], needed(out))
    p = subprocess.run([out], env={}, cwd="/", capture_output=True, timeout=10)
    require((p.returncode, p.stdout, p.stderr) == (42, b"", b""), p)
    # The library names its own dependency.
    compare_file(ref, out, *hosted("-rpath", "$ORIGIN", "--as-needed", "main.o", "more.so", "wrapper.so"))


def from_library(ref, bald):
    # wrap.so deliberately has no DT_NEEDED for leaf.so. The executable
    # references wrap, and wrap alone references leaf.
    for name, text in [
        ("wrap", "int leaf(void); int wrap(void){return leaf();}"),
        ("leaf", "int leaf(void){return 42;}"),
        ("alt", "int leaf(void){return 7;}"),
        ("middle", "int tail(void); int leaf(void){return tail();}"),
        ("tail", "int tail(void){return 42;}"),
        ("optional", "int leaf(void) __attribute__((weak)); int wrap(void){return leaf?7:42;}"),
        ("other", "int tail(void); int other(void){return tail();}"),
    ]:
        compile_c("gcc", name+".o", text)
        path = name+".so"
        run("ld.bfd", "-o", path, "-shared", "-soname", path, name+".o")
    link(ref, "already.so", ["-rpath", "$ORIGIN", "-shared", "-soname", "already.so",
                             "wrap.o", "leaf.so"])
    entry = assemble("entry", """
.globl _start
_start: call wrap@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
""")
    options = ["-pie", "--dynamic-linker", INTERP, "-rpath", "$ORIGIN", entry, "--as-needed"]
    cases = [
        ("wrap.so leaf.so alt.so", "wrap.so leaf.so", True),
        ("leaf.so wrap.so leaf.so", "wrap.so leaf.so", True),
        ("other.so wrap.so middle.so tail.so", "wrap.so middle.so tail.so", True),
        ("--no-as-needed wrap.so --as-needed leaf.so", "wrap.so leaf.so", True),
        ("optional.so leaf.so", "optional.so", False),
        ("already.so leaf.so", "already.so", False),
        ("other.so tail.so optional.so", "optional.so", False),
        ("wrap.so leaf.o alt.so", "wrap.so", False),
    ]
    for mode in ["ld.bfd", "ld.lld"]:
        tools = [[ref, "--flavor", mode], [mode]]
        if bald:
            tools.append([bald, "--flavor", mode])
        for i, (cmd, direct, pulled) in enumerate(cases):
            args = [*options, *cmd.split()]
            dropped = pulled and mode == "ld.lld"
            for j, tool in enumerate(tools):
                out = Path(f"from-dso-{mode}-{i}-{j}")
                if dropped and tool[0] == ref:
                    # LLD emits a program without a provider for a live
                    # call. The reference requires a closed executable.
                    run(*tool, "-o", out, *args, failure="wrap.so: undefined reference to `leaf'")
                    require(not out.exists(), out)
                    continue
                run(*tool, "-o", out, *args)
                if tool[0] == ref:
                    compare_file(ref, out, "--flavor", mode, *args)
                expected = ["wrap.so"] if dropped else direct.split()
                require(needed(out) == expected, (tool, cmd, needed(out), expected))
                if not dropped:
                    execute(out)
                else:
                    p = subprocess.run([out.resolve()], cwd="/", env={}, capture_output=True, timeout=10)
                    require(p.returncode == 127 and b"leaf" in p.stderr, (tool, cmd, p))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        inputs(ref)
        for flavor in ["ld.bfd", "ld.lld"]:
            shared(ref, bald, flavor)
            collected(ref, bald, flavor)
        indirect(ref)
        from_library(ref, bald)
    print("Lean DT_NEEDED matched GNU and LLD modes on positional, DSO, weak, versioned, collected and repeated inputs")


if __name__ == "__main__":
    main()
