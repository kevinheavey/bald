"""Link C and C++ programs for other machines with their cross compilers.

Each program is linked by the reference, GNU ld, LLD and Bald from the exact
command of the driver, against the C library of the cross compiler, and runs
in QEMU. All four must behave alike. A machine without a cross compiler or
emulator is skipped, unless it is named with --arch.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

import system_link
from link_reference_tools import require, run
from system_link import CLIENT, CXX, JUMPS, LOADER, PLUGIN, PROVIDER, SORT, START, UNUSED, USES, WORK

# The name of the target, of QEMU, and the e_machine of the output. QEMU's user
# mode does not know x32, so those only run if the kernel does (Debian's does
# with syscall.x32=y). Otherwise they are just linked and audited.
MACHINES = {
    "aarch64": ("aarch64-linux-gnu", "qemu-aarch64", 183),
    "riscv64": ("riscv64-linux-gnu", "qemu-riscv64", 243),
    "loongarch64": ("loongarch64-linux-gnu", "qemu-loongarch64", 258),
    "ppc64le": ("powerpc64le-linux-gnu", "qemu-ppc64le", 21),
    "i386": ("i686-linux-gnu", "qemu-i386", 3),
    "x32": ("x86_64-linux-gnux32", None, 62),
    "arm": ("arm-linux-gnueabihf", "qemu-arm", 40),
    "s390x": ("s390x-linux-gnu", "qemu-s390x", 22),
    "m68k": ("m68k-linux-gnu", "qemu-m68k", 4),
    "sh4": ("sh4-linux-gnu", "qemu-sh4", 42),
    "ppc32": ("powerpc-linux-gnu", "qemu-ppc", 20),
    "sparc64": ("sparc64-linux-gnu", "qemu-sparc64", 43),
}
# LLD has no support for the first two, refuses an option that GCC passes for the next, and
# lacks 32-bit relocations and thread-local storage for the last.
NO_LLD = ("m68k", "sh4", "sparc64", "x32")
# These have no indirect functions.
NO_IFUNC = ("m68k", "sh4")
# Clang 18 has no code generator for these, or looks for their libraries in the wrong place.
NO_CLANG = ("m68k", "sh4", "ppc32")
# The C library's startup file for a PIE has absolute addresses in its code.
NO_PIE = ("sh4",)

SELF = Path(__file__).with_name("system_link_self.c").read_text()
SELF_PART = "__thread int other = 3; int twice(int n) { return 2*n; }\n"
# Enough live registers that GCC saves them by calls with -Os.
REGISTERS = r"""
#include <stdio.h>
int next(int);
__attribute__((noinline)) int many(int a, int b, int c, int d, int e, int f, int g, int h) {
    unsigned s = 0;
    for (int k = 0; k < 5; k++) {
        s += next(a) + next(b) + next(c) * next(d) + next(e) + next(f) - next(g) * next(h);
        a = s % 101; b ^= a; c = (b + c) % 97; d -= c; e = (d ^ e) % 89; f += e; g ^= f; h = (g + h) % 83;
    }
    return s % 10007 + a + b + c + d + e + f + g + h;
}
__attribute__((noinline)) double real(double a, double b, double c, double d, double e, double f) {
    double s = 0;
    for (int k = 0; k < 4; k++) {
        s += next(k) + next(k + 1) * c + d * next(k) + e - f;
        a += s * .01; b += a; c -= b; d += c * .5; e += d; f += e;
    }
    return s + a + b + c + d + e + f;
}
#ifdef __powerpc64__
#include <altivec.h>
__attribute__((noinline)) static vector int vectors(vector int a, vector int b, vector int c) {
    vector int s = a;
    for (int k = 0; k < 4; k++) {
        s = vec_add(s, vec_add(a, b));
        next(k);
        a = vec_add(a, c); b = vec_add(b, s); c = vec_add(c, a);
    }
    return vec_add(s, vec_add(a, vec_add(b, c)));
}
static int lanes(void) {
    union { vector int v; int i[4]; } u;
    u.v = vectors((vector int){1, 2, 3, 4}, (vector int){5, 6, 7, 8}, (vector int){9, 1, 2, 3});
    return u.i[0] * 7 + u.i[3];
}
#else
static int lanes(void) { return 0; }
#endif
int main(void) { printf("%d %f %d\n", many(1, 2, 3, 4, 5, 6, 7, 8), real(1, 2, 3, 4, 5, 6), lanes()); return 0; }
"""
# Small functions with the code that erratum 843419 is about. Over many
# pages, some would start at each position of a page.
ERRATUM = r"""
#include <stdio.h>
int values[2] = {3, 4};
extern int (*const table[])(void), (*const table_end[])(void);
__asm__(".altmacro\n.macro small n\n.section .text.f\\n,\"ax\"\nf\\n: mov x10, sp\nadrp x8, values+4\n"
        "ldr x11, [x10]\nldr w0, [x8, :lo12:values+4]\nnop\nnop\nret\n"
        ".section .rodata.table,\"a\"\n.quad f\\n\n.endm\n"
        ".section .rodata.table,\"a\"\n.balign 8\n.globl table\ntable:\n"
        ".set i, 0\n.rept 3000\nsmall %i\n.set i, i+1\n.endr\n"
        ".section .rodata.table,\"a\"\n.globl table_end\ntable_end:\n.text\n");
int main(void) {
    int sum = 0;
    for (int (*const *f)(void) = table; f < table_end; f++) sum += (*f)();
    printf("%d\n", sum);
    return 0;
}
"""
# Compiler options that change the relocations of code, by machine. The
# second list is for programs at a fixed address.
CODE = {
    "aarch64": ([["-mcmodel=tiny"], ["-fpic"], ["-mbranch-protection=standard"], ["-mtls-size=12"], ["-mtls-size=32"],
                 ["-mtls-size=48"]], [["-mcmodel=large"]]),
    "riscv64": ([["-mcmodel=medany"], ["-march=rv64g"], ["-mno-relax"], ["-Os", "-msave-restore"]], [["-mcmodel=medlow"]]),
    "loongarch64": ([["-mcmodel=medium"], ["-mcmodel=extreme", "-mexplicit-relocs=always"],
                     ["-mtls-dialect=desc", "-fPIC", "-ftls-model=global-dynamic"]], []),
    "ppc64le": ([["-mcmodel=small"], ["-mcmodel=large"], ["-mlongcall"], ["-mcpu=power10"]], []),
    "i386": ([["-fpic"], ["-mtls-dialect=gnu2", "-fPIC", "-ftls-model=global-dynamic"], ["-fcf-protection=none"]], []),
    "x32": ([["-fpic"], ["-maddress-mode=long"]], []),
    "arm": ([["-marm"], ["-mthumb", "-fpic"], ["-marm", "-fPIC"], ["-mword-relocations"]], [["-mlong-calls"]]),
    "s390x": ([["-fpic"], ["-march=z13"], ["-fPIC", "-ftls-model=initial-exec"]], []),
    "m68k": ([["-fpic"], ["-fPIC"], ["-fPIC", "-ftls-model=initial-exec"]], []),
    "sh4": ([["-fpic"], ["-fPIC", "-ftls-model=initial-exec"]], []),
    "ppc32": ([["-fpic"], ["-fPIC"], ["-fPIC", "-ftls-model=initial-exec"]], [["-mlongcall"]]),
    "sparc64": ([["-fpic"], ["-fPIC", "-ftls-model=initial-exec"]], [["-mcmodel=medlow"], ["-mcmodel=medany"]]),
}
# A freestanding program knows the system calls of these.
SELF_MACHINES = ("aarch64", "riscv64", "loongarch64", "ppc64le")
# Programs that crash or compare functions wrongly when another linker made them, by
# the pattern of their names. The output of the others is still compared.
WRONG = (
    # GNU ld 2.42 gives a PIE a wrong address for its own indirect function.
    ("gnu", r"s390x-(start|tls|code).*-pie.*|s390x-scripts/(pie|static-pie)"),
    # LLD 23 starts static PIEs with a GOT that does not name the dynamic section, writes
    # hash tables with four-byte words, and gives a function another address in LARL.
    ("lld", r"s390x-(.*-static-pie.*|sysv|(stdio|lazy|noplt|relr)-no-pie.*)"),
    ("lld", r"ppc32-code-pie-fpic"),
    # The address of a PIE's own indirect function is code that needs the GOT register of the
    # program, but a library calls it with its own. Bald does the same.
    ("lld", r"i386-shared-(pie|pic)"),
    ("bald", r"i386-shared-(pie|pic)"),
    # The address of a library's function in x32 code needs a PLT entry, but Bald asks for a text relocation, like LLD.
    ("bald", r"x32-(libraries|sysv|.*no-pie.*)"),
    # Its PIEs crash here. One leaves the distance to a library's data to the loader.
    ("bald", r"x32-shared-(pie|pic)"),
    # LLD 23 gives a copied variable of s390x an old value.
    ("lld", r"s390x-shared-copies"),
)


def wrong(name):
    return tuple(who for who, pattern in WRONG if re.fullmatch(pattern, name))


# What some versions of LLD cannot link, by the text of its error.
LLD_LACKS = ("unknown relocation", ".Lla-relax-align", "undefined symbol: _savefpr_")


def tool(*names):
    return next(filter(None, map(shutil.which, names)), None)


def runs(cc):
    """Whether this computer runs what the compiler makes."""
    with tempfile.TemporaryDirectory() as d:
        run(cc, "-xc", "-static", "-", "-o", f"{d}/a", source="int main(void) { return 0; }")
        try:
            return subprocess.run([f"{d}/a"]).returncode == 0
        except OSError:
            return False


class Bench(system_link.Bench):
    def __init__(self, arch, reference, bald, clang, lld=None):
        self.arch = arch
        target, qemu, self.machine = MACHINES[arch]
        self.cc = tool(f"{target}-gcc", *(f"{target}-gcc-{n}" for n in (15, 14, 13)))
        self.cxx = tool(f"{target}-g++", *(f"{target}-g++-{n}" for n in (15, 14, 13)))
        self.qemu = qemu and tool(qemu, f"{qemu}-static")
        self.sysroot = Path("/usr")/target
        # Some tests use instructions of the newest processors.
        cpu = ("-cpu", "power10") if arch == "ppc64le" else ()
        self.runner = (self.qemu, *cpu, "-L", str(self.sysroot)) if qemu else () if runs(self.cc) else ("true",)
        gnu = tool(f"{target}-ld.bfd", f"{target}-ld")
        self.start = START if arch not in NO_IFUNC else START.replace(
            'static int which(void) __attribute__((ifunc("pick")));', "static int which(void) { return pick()(); }")
        lld = lld or tool("ld.lld-23", "ld.lld-22", "ld.lld")
        self.linkers = {"reference": reference, "gnu": gnu, "lld": lld, "bald": bald}
        if arch in NO_LLD:
            del self.linkers["lld"]
        self.clang = (clang, f"--target={target}")

    def missing(self):
        needed = {"gcc": self.cc, "g++": self.cxx, "qemu": self.qemu, **self.linkers}
        return [k for k, v in needed.items() if not v and (k != "qemu" or MACHINES[self.arch][1])]

    def has(self, name):
        path = run(self.cc, f"-print-file-name={name}").strip()
        return "/" in path


def objects(cc, sources, flags, where):
    out = []
    for i, code in enumerate(sources):
        src, obj = where/f"s{i}.{'cc' if '++' in cc[0] else 'c'}", where/f"s{i}.o"
        src.write_text(code)
        run(*cc, *flags, "-c", str(src), "-o", str(obj))
        out.append(str(obj))
    return out


def programs(b):
    """name, driver, sources, compile flags, link flags, environments"""
    now, never = {"QEMU_SET_ENV": "LD_BIND_NOW=1"}, {"QEMU_SET_ENV": "LD_BIND_NOT=1"}
    finish = [SORT, WORK]
    gcc, gxx = (b.cc,), (b.cxx,)
    modes = [("pie", "-fPIE", "-pie"), ("no-pie", "-fno-pie", "-no-pie"), ("static", "-fno-pie", "-static")]
    if b.arch in NO_PIE:
        modes.pop(0)
    # Some C libraries are built without support for this.
    if b.has("rcrt1.o"):
        modes.append(("static-pie", "-fPIE", "-static-pie"))
    for tag, c, l in modes:
        for level in ("-O0", "-O2"):
            yield f"stdio-{tag}{level}", gcc, finish, [level, c], [l, "-lm", "-pthread"], [{}]
        if b.arch not in NO_CLANG:
            yield f"clang-{tag}", b.clang, finish, ["-O2", c], [l, "-lm", "-pthread"], [{}]
        yield f"start-{tag}", gcc, [b.start], ["-fcommon", c], [l], [{}]
        yield f"start-O2-{tag}", gcc, [b.start], ["-fcommon", "-O2", c], [l], [{}]
        yield f"jumps-{tag}", gcc, [JUMPS], ["-O2", c], [l, "-lm"], [{}]
        yield f"gc-{tag}", gcc, [USES, UNUSED], ["-ffunction-sections", "-fdata-sections", c], \
            [l, "-Wl,--gc-sections"], [{}]
        yield f"cxx-{tag}", gxx, [CXX], [c], [l], [{}]
        yield f"cxx-O2-{tag}", gxx, [CXX], ["-O2", c], [l], [{}]
        # Every access goes through a call or a descriptor.
        yield f"tls-{tag}", gcc, [b.start], ["-fcommon", "-fPIC", "-O2", "-ftls-model=global-dynamic"], [l], [{}]
        yield f"tls-local-{tag}", gcc, [b.start], ["-fcommon", "-fPIC", "-O2", "-ftls-model=local-dynamic"], [l], [{}]
        if "static" not in tag:
            yield f"lazy-{tag}", gcc, finish, ["-O2", c], [l, "-Wl,-z,lazy", "-lm", "-pthread"], [{}, now, never]
            yield f"noplt-{tag}", gcc, finish, ["-O2", "-fno-plt", c], [l, "-lm", "-pthread"], [{}]
        yield f"relr-{tag}", gcc, finish, ["-O2", c], [l, "-Wl,-z,pack-relative-relocs", "-lm", "-pthread"], [{}]
        yield f"registers-{tag}", gcc, [REGISTERS, "int next(int n) { return 3*n + 1; }"], ["-Os", c], [l], [{}]
        always, fixed = CODE[b.arch]
        for flags in always + (fixed if "-fno-pie" == c else []):
            yield f"code-{tag}{''.join(flags)}", gcc, [b.start, "int more;"], ["-fcommon", "-O2", c, *flags], [l], [{}]
    bare = ["-O2", "-ffreestanding", "-fno-builtin", "-fno-stack-protector"]
    for tag, c, l in (("static", "-fno-pie", ["-static"]), ("static-pie", "-fPIE", ["-static-pie", "-Wl,--no-dynamic-linker"])):
        if b.arch not in SELF_MACHINES:
            break
        yield f"self-{tag}", gcc, [SELF, SELF_PART], [*bare, c], ["-nostdlib", *l], [{}]
    yield "sysv", gcc, finish, ["-O2"], ["-Wl,--hash-style=sysv", "-lm", "-pthread"], [{}]


def long(bench, where):
    """Code beyond the reach of a branch."""
    sizes = {"ppc64le": 36, "aarch64": 132}
    if bench.arch not in sizes:
        return
    far = "#include <stdio.h>\nint far(int), absent(void) __attribute__((weak));\nint back(int n) { return n + 1; }\n" \
        f"__asm__(\".section .text.a,\\\"ax\\\"\\n.space {sizes[bench.arch]}*1048576\\n.previous\");\n" \
        "int main(void) { if (absent) absent(); printf(\"%d\\n\", far(20)); return 0; }\n"
    near = "#include <string.h>\nint back(int);\nstatic int calls;\n" \
        "__attribute__((noinline)) static int here(int n) { calls++; return n * 2; }\n" \
        "int far(int n) { char b[40]; memset(b, n, sizeof b); return back(here(n)) + b[7] + calls; }\n"
    for c, l in (("-fPIE", "-pie"), ("-fno-pie", "-static"))[:2 if bench.arch == "ppc64le" else 1]:
        here = where/l
        here.mkdir()
        made = objects((bench.cc,), [far, near], ["-O2", c], here)
        out = here/"out"
        # Naming that many bytes would take most of the time.
        bench.link("reference", out, bench.cc, l, "-Wl,--build-id=none", *made)
        require(system_link.observe(out, runner=bench.runner) == (0, b"62\n", b""), "wrong result")


def program(bench, name, where, cc, sources, flags, ld, envs):
    made = objects(cc, sources, flags, where)
    skip = wrong(name)
    if "lld" in bench.linkers and "lld" not in skip:
        try:
            bench.link("lld", where/"trial", *cc, *made, *ld)
        except AssertionError as e:
            if not any(text in str(e) for text in LLD_LACKS):
                raise
            skip += ("lld",)
    out = system_link.compare(bench, where, lambda who, out: bench.link(who, out, *cc, *made, *ld), envs=envs, skip=skip)
    data = out.read_bytes()
    require(int.from_bytes(data[18:20], "big" if data[5] == 2 else "little") == bench.machine, "wrong machine")


def libraries(bench, where):
    """A library and programs that call, copy and replace its symbols."""
    provider = objects((bench.cc,), [PROVIDER], ["-fPIC", "-O2"], where)
    for tag, flags in (("pie", ["-fPIE", "-pie"]), ("no-pie", ["-fno-pie", "-no-pie"]), ("pic", ["-fPIC", "-pie"])):
        if "-pie" in flags and bench.arch in NO_PIE:
            continue
        here = where/tag
        here.mkdir()
        client = objects((bench.cc,), [CLIENT], ["-O2", flags[0]], here)

        def make(who, out):
            libs = here/who
            libs.mkdir()
            bench.link(who, libs/"libprovider.so", bench.cc, "-shared", "-Wl,-soname,libprovider.so.1", *provider)
            (libs/"libprovider.so.1").symlink_to("libprovider.so")
            bench.link(who, out, bench.cc, flags[1], *client, f"-L{libs}", "-lprovider", f"-Wl,-rpath,{libs}")

        system_link.compare(bench, here, make, envs=({}, {"QEMU_SET_ENV": "LD_BIND_NOW=1"}), skip=wrong(f"{bench.arch}-libraries"))


def plugins(bench, where):
    """dlopen, with thread-local storage in the library."""
    host, source = where/"host", where/"host.c"
    source.write_text(LOADER)
    run(bench.cc, str(source), "-o", str(host))
    # The local-dynamic model needs names that no other module can replace.
    hidden = PLUGIN.replace("__thread int shared", "static __thread int shared")
    for source, flags in ((PLUGIN, ["-O2"]), (PLUGIN, ["-O0"]), (hidden, ["-O2", "-ftls-model=local-dynamic"])):
        here = where/"".join(flags)
        here.mkdir()
        made = objects((bench.cc,), [source], ["-fPIC", *flags], here)
        seen = {}
        for who in bench.linkers:
            lib = here/f"{who}.so"
            bench.link(who, lib, bench.cc, "-shared", *made)
            seen[who] = system_link.observe(host, str(lib), runner=bench.runner)
        require(seen["reference"][0] == 0 and all(v == seen["reference"] for v in seen.values()), seen)


def erratum(bench, where):
    """No fragile code is left where the option forbids it."""
    if bench.arch != "aarch64":
        return
    made = objects((bench.cc,), [ERRATUM], [], where)

    def places(out):
        found = 0
        data = out.read_bytes()
        at = int.from_bytes(data[32:40], "little")
        for i in range(int.from_bytes(data[56:58], "little")):
            kind, flags, off, addr, _, size, _, _ = struct.unpack_from("<IIQQQQQQ", data, at+56*i)
            if kind == 1 and flags & 1:
                for p in range(off, off+size-12, 4):
                    word = struct.unpack_from("<4I", data, p)
                    found += (addr+p-off) % 4096 >= 0xff8 and word[0] & 0x9f000000 == 0x90000000 and \
                        word[2] & 0x3b0003e0 == 0x39000000 | (word[0] & 31) << 5
        return found

    # The driver may pass the option by default.
    for option, expected in (("-mno-fix-cortex-a53-843419", True), ("-mfix-cortex-a53-843419", False)):
        out = where/"out"
        for flags in (["-no-pie"], ["-static"]):
            bench.link("reference", out, bench.cc, option, *flags, *made)
            require(system_link.observe(out, runner=bench.runner)[1] == b"12000\n", "wrong sum")
            require((places(out) > 0) == expected, (option, places(out)))


def scripts(bench, where):
    """GNU ld's own scripts, which it prints."""
    # Its script for 32-bit PowerPC lets the linker choose between two places.
    if bench.arch == "ppc32":
        return
    for tag, c, link in (("no-pie", "-fno-pie", []), ("pie", "-fPIE", ["-pie"]), ("static", "-fno-pie", ["-static"])):
        if tag == "pie" and bench.arch in NO_PIE:
            continue
        here = where/tag
        here.mkdir()
        text = run(bench.linkers["gnu"], *[f for f in link if f == "-pie"], "--verbose").split("="*50)[1]
        (here/"default.ld").write_text(text)
        made = objects((bench.cc,), [bench.start], ["-fcommon", "-O2", c], here)
        system_link.compare(bench, here, lambda who, out: bench.link(
            who, out, bench.cc, *(link or ["-no-pie"]), *made, f"-Wl,-T,{here/'default.ld'}"), skip=("lld", "bald", *wrong(f"{bench.arch}-scripts/{tag}")))


def symbols(bench, where):
    """The symbol table and debug information follow code that moved, such as
    after the padding that the linker removes on RISC-V and LoongArch."""
    code = "#include <stdio.h>\n" + "".join(
        f"__attribute__((noinline)) int f{i}(int n) {{\n  puts(\"f{i}\");\n  return n * {i} + puts(\"-\");\n}}\n" for i in range(9))
    code += "int main(void) {" + "".join(f'printf("f{i} %p\\n", (void *)f{i}); f{i}(1);' for i in range(9)) + "return 0; }\n"
    prefix = str(bench.cc).rpartition("-gcc")[0]
    if not bench.qemu:
        return
    for link in ("-no-pie", "-static"):
        here = where/link
        here.mkdir()
        # LoongArch GCC 14 aligns code by itself.
        made = objects((bench.cc,), [code], ["-g", "-O1", "-fno-pie", "-falign-functions=32", "-falign-labels=16"], here)
        out = here/"out"
        bench.link("reference", out, bench.cc, link, *made)
        text = system_link.observe(out, runner=bench.runner)[1].decode()
        # The address of a Thumb function has its lowest bit set.
        seen = {name: int(value, 16) & (-2 if bench.arch == "arm" else -1) for name, value in re.findall(r"^(f\d) (0x[0-9a-f]+)$", text, re.MULTILINE)}
        table = {row[3]: (int(row[0], 16), int(row[1], 16)) for line in run(f"{prefix}-nm", "-S", str(out)).splitlines()
                 if len(row := line.split()) == 4}
        require(len(seen) == 9 and all(table[f][0] == a for f, a in seen.items()), (link, seen))
        for i in range(9):
            start, size = table[f"f{i}"]
            require(size and all(start+size <= table[f"f{j}"][0] or table[f"f{j}"][0] < start+1 for j in range(9)), "sizes overlap")
            # The last instruction is a return, on the line of the closing brace.
            step = 2 if bench.arch in ("riscv64", "arm") else 4
            where_ = run(f"{prefix}-addr2line", "-fe", str(out), hex(start), hex(start+size-step)).split()
            require(where_[0] == where_[2] == f"f{i}" and where_[1].endswith(f":{4*i+2}"), (link, i, where_))
            if bench.arch != "ppc64le":
                require(where_[3].endswith(f":{4*i+5}"), (link, i, where_))


def refusals(bench, where):
    """Files for two machines never mix."""
    good = objects((bench.cc,), [USES, "int live(void) { return 1; }"], [], where)
    other = where/"other.o"
    (where/"other.c").write_text("int more(void) { return 1; }")
    run("gcc", "-c", str(where/"other.c"), "-o", str(other))
    bench.link("reference", where/"out", bench.cc, *good, str(other), failure="expected a file for")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", type=Path, help="LLD 23 or later. LLD 18 links some of the programs wrongly")
    parser.add_argument("--arch", action="append", choices=MACHINES, help="require these machines and skip others")
    parser.add_argument("--only", help="run the cases whose name contains this text")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    options = parser.parse_args()
    cases = []
    for arch in options.arch or MACHINES:
        bench = Bench(arch, options.reference.resolve(), options.bald.resolve(), options.clang, options.lld and options.lld.absolute())
        if missing := bench.missing():
            require(not options.arch, f"{arch} needs {', '.join(missing)}")
            print(f"skipped {arch}, which needs {', '.join(missing)}")
            continue
        cases += [(bench, f"{arch}-{f.__name__}", f) for f in (libraries, plugins, erratum, long, scripts, symbols, refusals)]
        for name, *rest in programs(bench):
            cases.append((bench, f"{arch}-{name}", lambda b, w, rest=rest, full=f"{arch}-{name}": program(b, full, w, *rest)))
    if options.only:
        cases = [c for c in cases if options.only in c[1]]
    require(cases, "no matching case")

    with tempfile.TemporaryDirectory(prefix="system-link-arch-") as root:
        def one(case):
            bench, name, f = case
            where = Path(root)/name
            where.mkdir()
            try:
                f(bench, where)
            except Exception as e:  # noqa: BLE001 - report every failing case
                return f"{name}: {type(e).__name__}: {e}"
            finally:
                shutil.rmtree(where)
            return None
        with ThreadPoolExecutor(options.jobs) as pool:
            failed = [r for r in pool.map(one, cases) if r]
    for r in failed:
        print(r)
    require(not failed, f"{len(failed)} of {len(cases)} cases failed")
    print(f"{len(cases)} cross links behaved the same with every linker")


if __name__ == "__main__":
    main()
