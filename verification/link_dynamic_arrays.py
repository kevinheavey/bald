"""Compare real glibc initialization and finalization through PLT and array relocations."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_objects import compile_c, link
from link_libc import ARGS
from link_reference_tools import assemble, require, run


# Keep the DSOs independent of libc. The byte stream records actual calls
# without buffering, even when the last handle closes or exit runs fini.
SINK = r"""
void event(char c) {
    long result = 1;
    __asm__ volatile("syscall" : "+a"(result) : "D"(1L), "S"(&c), "d"(1L)
                     : "memory", "rcx", "r11");
}
__attribute__((constructor)) static void begin(void) {event('L');}
__attribute__((destructor)) static void end(void) {event('l');}
void notify(void) {event('D');}
"""

CALLER = """
extern void event(char);
__attribute__((constructor(400))) static void first(void) {event('A');}
__attribute__((destructor(400))) static void last(void) {event('a');}
__attribute__((constructor(200))) static void early(void) {event('E');}
__attribute__((destructor(200))) static void late(void) {event('e');}
__attribute__((constructor)) void published(void) {event('P');}
__attribute__((destructor)) static void finish(void) {event('p');}
void visit(void) {event('V');}
"""

MORE = """
extern void event(char), notify(void);
__attribute__((constructor(400))) static void also(void) {event('B');}
__attribute__((destructor(400))) static void again(void) {event('b');}
__attribute__((section(".init_array.300"),used)) static void (*const call)(void) = notify;
"""

HOST = """
#include <dlfcn.h>
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    for (int i = 0; i < 2; ++i) {
        void *a = dlopen(argv[1], RTLD_LAZY), *b = dlopen(argv[1], RTLD_NOW);
        if (!a || !b || a != b) return 2;
        void (*visit)(void) = dlsym(a, "visit");
        if (!visit || dlclose(a)) return 3;
        visit();
        if (dlclose(b)) return 4;
    }
    return 0;
}
"""

APP = """
extern void visit(void), event(char);
static void pre(void) {event('S');}
__attribute__((section(".preinit_array"),used)) static void (*const start)(void) = pre;
__attribute__((constructor)) static void init(void) {event('I');}
__attribute__((destructor)) static void fini(void) {event('i');}
int main(void) {visit(); return 0;}
"""


def inspect(ref, out, args, arrays):
    b = out.read_bytes()
    chunks = sections(b)
    offset, size = chunks[".dynamic"]
    tags = {tag: (value, pos) for pos in range(0, size, 16)
            for tag, value in [struct.unpack_from("<QQ", b, offset+pos)]}
    for label, addr, sz, count in arrays:
        require(chunks[label] == (tags[addr][0], tags[sz][0]) and tags[sz][0] == 8*count,
                (label, tags, chunks))
        for key in [addr, sz]:
            damaged(ref, out, args, ".dynamic", tags[key][1]+8, "uncaught exception")
        damaged(ref, out, args, label, 0, "uncaught exception")
    damaged(ref, out, args, ".rela.dyn", 16, "uncaught exception")


def check(ref, bald, cc):
    compile_c(cc, "sink.o", SINK)
    link(ref, "sink.so", ["-shared", "-soname", "sink.so", "--version", "SINK_1", "sink.o"])
    # Constructors can be the library's only public effect.
    compile_c(cc, "only.o", """
        extern void event(char);
        __attribute__((constructor)) static void effect(void) {event('O');}
    """)
    link(ref, "only.so", ["-rpath", "$ORIGIN", "-shared", "-soname", "only.so", "only.o", "sink.so"])
    require(run("env", "-i", "LD_PRELOAD=./only.so", "/bin/true") == "LOl", "constructor only")
    compile_c(cc, "caller.o", CALLER)
    compile_c(cc, "more.o", MORE)
    compile_c(cc, "app.o", APP)
    compile_c(cc, "override.o", "extern void event(char); void published(void) {event('X');}")
    link(ref, "override.so", ["-rpath", "$ORIGIN", "-shared", "-soname", "override.so",
                              "override.o", "sink.so"])
    run("gcc", "-x", "c", "-", "-o", "host", "-ldl", source=HOST)
    for name, tool in [("lean", ref), ("bfd", "ld.bfd")] + ([("bald", bald)] if bald else []):
        out = Path(name+".so").resolve()
        args = ["-rpath", "$ORIGIN", "-shared", "-soname", out.name, "caller.o", "more.o", "sink.so"]
        if tool == ref:
            link(ref, out, args)
            inspect(ref, out, args, [(".init_array", 25, 27, 5), (".fini_array", 26, 28, 4)])
            rels = run("readelf", "-Wr", out)
            for sym in ["published", "notify@SINK_1"]:
                require(any("R_X86_64_64 " in row and sym in row for row in rels.splitlines()), rels)
        else:
            run(tool, "-o", out, *args)
        for mode in [[], ["LD_BIND_NOW=1"], ["LD_BIND_NOT=1"]]:
            events = run("env", "-i", *mode, "./host", out)
            require(events == "LEDABPVpbael"*2, (cc, name, mode, events))
    app = Path("app").resolve()
    args = ["-rpath", "$ORIGIN", *ARGS, "app.o", "lean.so", "sink.so"]
    link(ref, app, args)
    inspect(ref, app, args, [(".preinit_array", 32, 33, 1), (".init_array", 25, 27, 1),
                             (".fini_array", 26, 28, 1)])
    for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
        if option.startswith("-B"):
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        run("gcc", "-pie", option, "-Wl,-rpath,$ORIGIN", "-o", "other", "app.o", "lean.so", "sink.so")
        for mode in [[], ["LD_BIND_NOW=1"], ["LD_BIND_NOT=1"]]:
            for env, public in [([], "P"), (["LD_PRELOAD=./override.so"], "X")]:
                for exe in [app, "./other"]:
                    events = run("env", "-i", *mode, *env, exe)
                    require(events == "SLEDAB"+public+"IVipbael", (exe, option, mode, env, events))


def rejected(ref):
    for i, (array, entry, msg) in enumerate([
        (".preinit_array", ".quad func", "cannot have a preinit"),
        (".init_array", ".quad 0", "incomplete callback array"),
        (".init_array.65536", ".quad func", "expected ordinary"),
        (".init_array", ".quad func+1", "invalid local callback"),
        (".fini_array", ".quad val", "invalid local callback"),
        (".init_array", ".long func,0", "invalid callback relocation"),
    ]):
        obj = assemble("bad"+str(i), f"""
.text
.type func,@function
func: ret
.data
val: .quad 0
.section {array},"aw",@{array.split('.')[1]}
{entry}
""")
        run(ref, "-o", "bad.so", "-shared", "-soname", "bad.so", obj, failure=msg)
    weak = assemble("weak", """
.weak absent
.type absent,@function
.section .init_array,"aw",@init_array
.quad absent
""")
    run(ref, "-o", "bad.so", "-shared", "-soname", "bad.so", weak,
        failure="expected non-optional callback")
    require(not Path("bad.so").exists(), "published an invalid callback")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            check(ref, bald, cc)
            rejected(ref)
    print("Lean preinit, constructor and destructor arrays passed priority, interposition and dlclose checks")


if __name__ == "__main__":
    main()
