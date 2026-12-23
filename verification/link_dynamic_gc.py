"""Trace ordinary PIE and shared library roots through live x86-64 references."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import tempfile

from link_dynamic import damaged, observe, sections
from link_dynamic_host_scope import executable, opens, SUPPLY, USE
from link_dynamic_needed import needed
from link_dynamic_objects import compile_c, link
from link_dynamic_scope import execute
from link_libc import INTERP
from link_libc_gc import frames
from link_reference_tools import assemble, compare_file, require, run


PIE = ["-pie", "--dynamic-linker", INTERP]
GC = ["--gc-sections", "--eh-frame-hdr", "-rpath", "$ORIGIN"]
ENTRY = """
.section .text.entry,"ax"
.globl _start
_start:
    call work@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
"""
CODE = """
extern int adjust(int), missing(void), spare(void);
extern int data;
int work(void) { return adjust(data); }
int alias(void) __attribute__((alias("work")));
__attribute__((visibility("hidden"))) int dead(void) { return missing()+spare(); }
static long a[128] __attribute__((used)) = {71,72};
"""


def invoke(tool, flavor, ref, out, args):
    cmd = [tool] if tool == flavor else [tool, "--flavor", flavor]
    run(*cmd, "-o", out, *args)
    if tool == ref:
        compare_file(ref, out, *cmd[1:], *args)


def regular(ref, bald, cc):
    compile_c(cc, "supply.o", "int data=40; int adjust(int x){return x+2;}")
    compile_c(cc, "spare.o", "int spare(void){return 9;}")
    for name in ["supply", "spare"]:
        link(ref, name+".so", ["-shared", "-soname", name+".so", name+".o"])
    compile_c(cc, "work.o", CODE)
    assemble("start", ENTRY)
    for flavor in ["ld.bfd", "ld.lld"]:
        tools = [ref, flavor] + ([bald] if bald else [])
        for i, tool in enumerate(tools):
            for pie in [False, True]:
                out = Path(f"gc-{flavor}-{i}-{pie}")
                mode = [*PIE, "start.o"] if pie else ["-shared", "-soname", "libwork.so"]
                args = [*GC, "-z", "defs", *mode, "work.o", "--as-needed", "spare.so", "supply.so"]
                invoke(tool, flavor, ref, out, args)
                deps = ["spare.so", "supply.so"] if flavor == "ld.bfd" else ["supply.so"]
                require(needed(out) == deps, (tool, flavor, out, needed(out)))
                rows = run("readelf", "-Wr", out)
                require(all(n not in rows for n in ["missing", "spare", "dead"]), rows)
                require("adjust" in rows and "JUMP_SLOT" in rows and "data" in rows and "GLOB_DAT" in rows, rows)
                if pie:
                    execute(out)
                else:
                    observe(out, "assert lib.alias() == lib.work(); print(lib.alias())", "42")
                symbols = run("readelf", "-W", "--dyn-syms", out)
                require(("alias" in symbols) != pie and "missing" not in symbols, symbols)
                if tool == ref:
                    require(frames(out) == 1, "dead function's FDE survived")
                    if flavor == "ld.bfd":
                        for sec in [".text", ".eh_frame_hdr", ".rela.plt", ".rela.dyn"]:
                            damaged(ref, out, args, sec, 0, "link-reference: ")
    # A visible spare function is pinned by -E and by default for a
    # shared object. A local version-script rule removes its root.
    compile_c(cc, "visible.o", CODE.replace('__attribute__((visibility("hidden")))', ''))
    Path("only.map").write_text("API { global: work; alias; local: *; };")
    run(ref, "-o", "bad", *GC, "-E", *PIE, "start.o", "visible.o", "supply.so",
        failure="undefined reference to `missing'")
    args = [*GC, "-z", "defs", "-shared", "-soname", "named.so", "--version-script=only.map",
            "visible.o", "supply.so"]
    link(ref, "named.so", args)
    observe("named.so", "print(lib.alias())", "42")
    require("alias@@API" in run("readelf", "--dyn-syms", "-W", "named.so"), "lost alias version")
    run(ref, "--repair", "named.so", "-o", "bad", *args, "--no-gc-sections",
        failure="undefined reference to `missing'")
    require(not Path("bad").exists(), "bad repair installed")


def roots(ref, cc):
    compile_c(cc, "demand.o", "extern int callback(void); int work(void){return callback();}")
    link(ref, "demand.so", ["-shared", "-soname", "demand.so", "demand.o"])
    compile_c(cc, "body.o", "int callback(void){return 42;} int unused(void){return 7;}")
    args = [*GC, *PIE, "start.o", "body.o", "--as-needed", "demand.so"]
    link(ref, "callback", args)
    execute(Path("callback"))
    symbols = run("readelf", "--dyn-syms", "-W", "callback")
    require("callback" in symbols and "unused" not in symbols, symbols)

    # In LLD's flavor a strong reference makes a live weak one mandatory even
    # from a dead function. The weak one alone does not retain the provider.
    compile_c(cc, "optional.o", "int spare(void) __attribute__((weak)); int work(void){return spare?1:42;}")
    compile_c(cc, "discard.o", "int spare(void); int dead(void){return spare();}")
    for extra, deps, binding, status in [([], [], "WEAK", 42), (["discard.o"], ["spare.so"], "GLOBAL", 1)]:
        args = [*GC, *PIE, "start.o", *extra, "optional.o", "--as-needed", "spare.so"]
        for tool in [ref, "ld.lld"]:
            invoke(tool, "ld.lld", ref, "weak-app", args)
            require(needed("weak-app") == deps, (tool, args, needed("weak-app")))
            names = run("readelf", "--dyn-syms", "-W", "weak-app")
            require(any(binding in l and "spare" in l for l in names.splitlines()), names)
            execute(Path("weak-app"), status)

    # GCC can use cmpq $1 plus sbb for a weak function test. Changing
    # that trailing immediate must invalidate the proof of the RIP base.
    assemble("compare", """
    .text
    .weak spare
    .globl work
    work: cmpq $1,spare@GOTPCREL(%rip)
        sbb %eax,%eax
        and $42,%eax
        ret
    """)
    args = [*GC, *PIE, "start.o", "compare.o"]
    app = Path("compare")
    link(ref, app, args)
    execute(app)
    data = app.read_bytes()
    start, size = sections(data)[".text"]
    field = data[start:start+size].index(b"\x48\x83\x3d")+3
    damaged(ref, app, args, ".text", field+4, "link-reference: ")

    # The call from a retained DSO introduces a root in the executable.
    # Its GOT/PLT use must feed back into LLD dependency selection.
    compile_c(cc, "callback.o", "int adjust(int); int callback(void){return adjust(40);}")
    args = [*GC, *PIE, "start.o", "callback.o", "--as-needed", "supply.so", "demand.so"]
    invoke(ref, "ld.lld", ref, "loop", args)
    require(needed("loop") == ["supply.so", "demand.so"], needed("loop"))
    execute(Path("loop"))

    # An initializer pins its private function, and its data dependency
    # survives even though no exported symbol names that contribution.
    compile_c(cc, "plugin.o", USE + """
    static volatile int stamp;
    __attribute__((constructor)) static void init(void) {stamp = 11;}
    extern int missing(void);
    static int dead(void) __attribute__((used));
    static int dead(void){return missing();}
    """)
    app = executable("loader", extra=SUPPLY)
    args = [*GC, "-shared", "-soname", "use.so", "plugin.o"]
    link(ref, "use.so", args)
    opens(ref, app, args)
    require(frames(Path("use.so")) == 2, "expected initializer and test")
    execute(app, env={"LD_LIBRARY_PATH": str(Path.cwd())})
    run(ref, "--repair", "use.so", "-o", "again", *args)
    require(Path("again").read_bytes() == Path("use.so").read_bytes(), "collected plugin repair")


def exports(ref, bald):
    # 'extra' shares a live section with three required public names.
    # _start is live independently and neither needs a dynamic row.
    assemble("pie", """
.section .text.entry,"ax"
.globl _start
_start: call calc@PLT; mov %eax,%edi; mov $60,%eax; syscall
.section .text.other,"ax"
.globl override, required, optional, extra, hidden
.type override,@function
.type required,@function
.type optional,@function
.hidden hidden
override: mov $42,%eax; ret
required: ret
optional: ret
extra: ret
hidden: ret
""")
    obj = assemble("library", """
.text
.globl calc, override
.type calc,@function
.type override,@function
.weak optional
calc: jmp override@PLT
override: mov $1,%eax; ret
.data
.quad required,optional
""")
    link(ref, "interpose.so", ["-shared", "-soname", "interpose.so", obj])
    for flavor in ["ld.bfd", "ld.lld"]:
        for i, tool in enumerate([ref, flavor]+([bald] if bald else [])):
            for sweep in ["--gc-sections", "--no-gc-sections"]:
                for publish in [False, True]:
                    out = Path(f"exports-{flavor}-{i}-{sweep}-{publish}")
                    flags = ["-E"] if publish else ["-E", "--no-export-dynamic"]
                    args = [*flags, sweep, "-rpath", "$ORIGIN", *PIE, "pie.o", "interpose.so"]
                    invoke(tool, flavor, ref, out, args)
                    execute(out)
                    names = {row.split()[-1] for row in run("readelf", "-W", "--dyn-syms", out).splitlines()
                             if "GLOBAL" in row}
                    require({"override", "required", "optional"} <= names and "hidden" not in names, names)
                    require(("_start" in names) == publish and ("extra" in names) == publish, names)
    # A dropped library must not make its own request live.
    obj = assemble("unused", ".data\n.globl anchor\nanchor: .quad extra")
    link(ref, "unused.so", ["-shared", "-soname", "unused.so", obj])
    args = [*GC, *PIE, "pie.o", "interpose.so", "--as-needed", "unused.so"]
    link(ref, "private", args)
    require("extra" not in run("readelf", "-W", "--dyn-syms", "private"), "inactive export")
    run(ref, "--repair", "private", "-o", "public", "-E", *args)
    require("extra" in run("readelf", "-W", "--dyn-syms", "public"), "missing public export")
    run(ref, "--repair", "public", "-o", "again-private", *args)
    require(Path("private").read_bytes() == Path("again-private").read_bytes(), "export policy repair")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        exports(ref, bald)
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            regular(ref, bald, cc)
            roots(ref, cc)
    print("Collected ordinary DSOs, PIEs and plugins passed alias, GOT, PLT, root and dependency checks")


if __name__ == "__main__":
    main()
