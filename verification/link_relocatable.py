"""Combine objects with `-r`, then link the result again with every linker."""

import argparse
from contextlib import chdir
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

from link_output import debug
from link_reference_tools import compare_file, require, run, static_link, static_producers


# Archive selection, COMMON, weak and hidden names, TLS, merged strings,
# constructors, COMDAT templates and exceptions all have to survive.
CXX = {
    "one": r"""
#include <stdexcept>
extern "C" int printf(const char *, ...);
template <class T> struct Box { static int made; T v; Box(T x) : v(x) { made++; } T get() const { return v; } };
template <class T> int Box<T>::made = 0;
inline int shared_counter() { static int n = 0; return ++n; }
extern "C" { int common_value; __attribute__((weak)) int choose() { return 1; } int from_archive(int); }
__attribute__((visibility("hidden"))) extern int hidden_value;
extern thread_local int perthread;
static const char *text = "shared text";
extern const char *other_text();
struct Early { Early() { common_value += 5; } } early;
int check(int);
int main() {
  Box<int> b(3);
  int caught = 0;
  try { check(7); } catch (const std::runtime_error &e) { caught = e.what()[0]; }
  printf("%d %d %d %d %d %d %d %s %s\n", b.get(), Box<int>::made, shared_counter(), choose(), common_value,
         hidden_value + perthread, caught, text, other_text());
  return from_archive(2);
}
""",
    "two": r"""
#include <stdexcept>
template <class T> struct Box { static int made; T v; Box(T x) : v(x) { made++; } T get() const { return v; } };
template <class T> int Box<T>::made = 0;
inline int shared_counter() { static int n = 0; return ++n; }
extern "C" { extern int common_value; int choose() { return 2; } }
__attribute__((visibility("hidden"))) int hidden_value = 40;
thread_local int perthread = 2;
static const char *text = "shared text";
const char *other_text() { return text; }
struct Late { Late() { common_value += shared_counter(); Box<int> b(1); } } late;
int check(int x) { if (x > 5) throw std::runtime_error("x"); return x; }
""",
    "arch": "extern \"C\" int from_archive(int x) { return x * 6; }\n",
    "never": "extern \"C\" int never() { return 1; }\n",
}
EXPECTED = (12, "3 2 2 2 6 42 120 shared text shared text\n")


def compile_cxx(cc, *flags):
    for name, source in CXX.items():
        Path(name + ".cc").write_text(source)
        subprocess.run([cc, *flags, "-c", name + ".cc"], check=True)
    Path("libarch.a").unlink(missing_ok=True)
    run("ar", "rcs", "libarch.a", "never.o", "arch.o")
    return ["one.o", "two.o", "libarch.a"]


def names(path):
    """Every global symbol with its letter, and how many locals there are."""
    rows = [line.split() for line in run("nm", path).splitlines()]
    return {(r[-1], r[-2]) for r in rows if r[-2].isupper() or r[-2] in "uvw"}


def combine(ref, out, *args):
    Path(out).unlink(missing_ok=True)
    run(*static_link(ref), "-o", out, "-r", *args)
    run(ref, "--check", out, "-r", *args)
    p = subprocess.run(["readelf", "-SrsW", out], capture_output=True, text=True)
    require(p.returncode == 0 and not p.stderr, (out, p.stderr))
    require("Type:                              REL (" in run("readelf", "-h", out), out)


def observe(path):
    p = subprocess.run([f"./{path}"], capture_output=True, text=True, timeout=10)
    return p.returncode, p.stdout


def programs(ref, partial, final):
    for cc, flags in (("g++", ["-g"]), ("g++", ["-O2"]), ("g++", ["-O1", "-ffunction-sections", "-fdata-sections"]),
                      ("clang++", ["-g", "-fPIC"]), ("clang++", ["-O2", "-fPIC", "-fcommon"])):
        inputs = compile_cxx(cc, *flags)
        combine(ref, "lean.o", *inputs)
        mine = names("lean.o")
        require("never" not in {n for n, _ in mine}, "selected an unused archive member")
        for name, command in partial.items():
            run(*command, "-r", "-o", "other.o", *inputs)
            theirs = names("other.o")
            require(theirs == mine, (cc, flags, name, theirs ^ mine))
        # Combining in steps gives an equivalent object.
        combine(ref, "half.o", "one.o")
        combine(ref, "again.o", "half.o", "two.o", "libarch.a")
        for obj in ("lean.o", "again.o"):
            for name, driver in final.items():
                run("g++", *driver, "-o", "program", obj)
                require(observe("program") == EXPECTED, (cc, flags, obj, name, observe("program")))
        run("g++", "-Wl,--gc-sections", "-o", "program", "lean.o")
        require(observe("program") == EXPECTED, "different program after section collection")
        if "-g" in flags:
            run("g++", "-o", "program", "lean.o")
            text = debug("program", ["break check", "run", "print x", "up", "info locals"])
            require("check (x=7) at two.cc:" in text and "b = {" in text, text)


FREESTANDING = {
    "start": """
extern int counter, add(int, int);
extern __thread int tls;
static __thread int mine = 1;
int shared;
__attribute__((noreturn)) void _start(void) {
  __asm__("and $-16, %rsp");
  int code = add(counter, 3) + shared + (&tls != &mine);
  __asm__ volatile("syscall" :: "a"(60), "D"(code));
  __builtin_unreachable();
}
""",
    "math": "int counter = 8; __thread int tls; extern int shared;\nint add(int a, int b) { return a + b + shared; }\n",
}


def freestanding(ref, partial, statics):
    """The reference links its own `-r` output, and that of other linkers."""
    for flags in (["-g"], ["-O2"], ["-g", "-fcommon", "-fdata-sections"]):
        for name, source in FREESTANDING.items():
            Path(name + ".c").write_text(source)
            run("gcc", "-ffreestanding", "-fno-stack-protector", "-fcf-protection=none", "-fno-pic",
                *flags, "-c", name + ".c")
        combine(ref, "lean.o", "start.o", "math.o")
        for name, command in partial.items():
            run(*command, "-r", "-o", f"{name}.o", "start.o", "math.o")
        for obj in ["lean", *partial]:
            Path("program").unlink(missing_ok=True)
            run(*static_link(ref), "-o", "program", f"{obj}.o")
            compare_file(ref, "program", "-static", f"{obj}.o")
            require(observe("program") == (12, ""), (flags, obj, observe("program")))
        for name, command in statics.items():
            run(*command, "-o", "program", "lean.o")
            require(observe("program") == (12, ""), (flags, name))


def options(ref, partial):
    inputs = compile_cxx("g++", "-g")
    combine(ref, "full.o", *inputs)
    combine(ref, "nodebug.o", "-S", *inputs)
    combine(ref, "nolocals.o", "-x", *inputs)
    combine(ref, "packed.o", "--compress-debug-sections=zlib", *inputs)
    require(".debug_info" not in run("readelf", "-SW", "nodebug.o"), "kept debug sections")
    require(re.search(r"\.debug_info.* C ", run("readelf", "-SW", "packed.o")), "nothing compressed")
    require("_ZL4text" in run("nm", "full.o") and "_ZL4text" not in run("nm", "nolocals.o"), "wrong locals")
    for obj in ("nodebug.o", "nolocals.o", "packed.o"):
        require(names(obj) == names("full.o"), obj)
        run("g++", "-o", "program", obj)
        require(observe("program") == EXPECTED, (obj, observe("program")))
    Path("wrap.c").write_text("extern int __real_from_archive(int);\n"
                              "int __wrap_from_archive(int x) { return __real_from_archive(x) + 1; }\n")
    run("gcc", "-fPIC", "-c", "wrap.c")
    combine(ref, "wrapped.o", "--wrap=from_archive", *inputs[:2], "wrap.o", inputs[2])
    run("g++", "-o", "program", "wrapped.o")
    require(observe("program") == (EXPECTED[0]+1, EXPECTED[1]), observe("program"))
    for flags, reason in ((["--gc-sections"], "--gc-sections"), (["--defsym=x=1"], "--defsym"),
                          (["-static-pie"], "-r conflicts with")):
        run(*static_link(ref), "-o", "bad.o", "-r", *flags, *inputs, failure=reason)
    run(*static_link(ref), "-o", "bad.o", "-r", "one.o", "one.o", failure="uplicate")
    require(not Path("bad.o").exists(), "wrote output after an error")


COMMONS = """
__asm__(".globl tls; .type tls,@tls_object; .comm tls,4,8");
char one; double eight; extern __thread int tls; __attribute__((aligned(64))) int table[5];
static int first = 1; int set, zero[3] = {0};
int main(void) {
  return one + eight + tls + table[4] + zero[2] + (long)table % 64 + (long)&eight % 8 + (&one == (char *)&set) + 41 + first;
}
"""


def storage(path):
    """The section of every global object with its size, for those that need no storage in a file."""
    sections = dict(re.findall(r"^ *\[ *(\d+)\] (\S+) +NOBITS", run("readelf", "-SW", path), re.M))
    rows = re.findall(r": ([0-9a-f]+) +(\d+) (?:OBJECT|TLS) +GLOBAL +\S+ +(\S+) (\w+)$", run("readelf", "-sW", path), re.M)
    return {name: (int(value, 16), int(size), sections.get(place, place)) for value, size, place, name in rows}


def commons(ref, partial):
    """-d gives COMMON symbols storage in relocatable output."""
    Path("common.c").write_text(COMMONS)
    Path("other.c").write_text("extern int set; double eight; int table[9]; int get(void) { return set; }\n")
    for model in ("small", "medium"):
        for name in ("common", "other"):
            run("gcc", "-fcommon", f"-mcmodel={model}", "-mlarge-data-threshold=30", "-c", name + ".c")
        inputs = ["common.o", "other.o"]
        combine(ref, "plain.o", *inputs)
        require({p for _, _, p in storage("plain.o").values()} >= {"COM"}, storage("plain.o"))
        for option in ("-d", "-dc", "-dp", "--dc"):
            combine(ref, "lean.o", option, *inputs)
            mine = storage("lean.o")
            require(mine["table"][1] == 36 and mine["table"][0] % 64 == 0 and mine["eight"][0] % 8 == 0, mine)
            for who, command in partial.items():
                if "lld" in who:
                    continue
                run(*command, "-r", option, "-o", "other-d.o", *inputs)
                theirs = storage("other-d.o")
                # GNU ld 2.42 puts thread-local COMMON into .bss, where no final link can use it.
                require({n: x[1:] for n, x in mine.items() if n != "tls"} ==
                        {n: x[1:] for n, x in theirs.items() if n != "tls"}, (who, model, mine, theirs))
            require(mine["tls"][1:] == (4, ".tbss"), mine)
            places = sorted((p, v, v + s) for v, s, p in mine.values())
            require(all(a[0] != b[0] or a[2] <= b[1] for a, b in zip(places, places[1:])), ("overlap", places))
            run("gcc", "-o", "program", "lean.o")
            require(observe("program") == (42, ""), (option, observe("program")))
    # LLD ignores -d and has no other spelling.
    flavor = ["--flavor", "ld.lld"]
    combine(ref, "lean.o", *flavor, "-d", *inputs)
    require(storage("lean.o") == storage("plain.o"), storage("lean.o"))
    run(*static_link(ref), "-o", "bad.o", *flavor, "-r", "-dc", *inputs, failure="LLD has no option -dc")


SECTIONS = """
.section .text.shared,"axG",@progbits,shared,comdat
.globl shared
shared: ret
.section .text.a,"ax"
.La: call shared
.section .data.x,"aw"; .long 1
.section .data1,"aw"; .long 1
.section .rodata.str,"aMS",@progbits,1; .string "abc"
.section .init_array,"aw",@init_array; .quad .La
.section .tdata.x,"awT"; .long 1
.section .bss.x,"aw",@nobits; .zero 4
.section .debug_line_str,"MS",@progbits,1; .string "x"
.section .debug_other,""; .long 1
.section plain,"aw"; .long 1
.section .rodata,"a"; .long 1
"""


def table(path):
    """Name, type and flags of every section with contents. LLD's strings are shorter, as it merges them."""
    rows = re.findall(r"^ *\[ *\d+\] (\S+) +(\S+) +\S+ \S+ (\S+) \S+ +([A-Zlxo]*) ", run("readelf", "-SW", path), re.M)
    return sorted((n, k, f) for n, k, size, f in rows if k not in ("RELA", "SYMTAB", "STRTAB") and int(size, 16))


def separate(ref, partial):
    """-Ur, --unique and --force-group-allocation decide which sections of the inputs join."""
    Path("one.s").write_text(SECTIONS)
    run("gcc", "-c", "one.s")
    shutil.copy("one.o", "two.o")
    inputs = ["one.o", "two.o"]
    shapes = {}
    for args in (["-r"], ["-Ur"], ["-r", "--force-group-allocation"], ["-r", "--unique"], ["-r", "--unique=.data.x", "--unique=pl?in"],
                 ["-r", "--unique=.data*", "--unique=.rodata", "--force-group-allocation"], ["-r", "--unique", "--unique=.[dr][ao]*"]):
        run(*static_link(ref), "-o", "lean.o", *args, *inputs)
        run(ref, "--check", "lean.o", *args, *inputs)
        mine = shapes[" ".join(args)] = table("lean.o")
        for who, command in partial.items():
            # LLD 18 lacks --force-group-allocation.
            if who == "lld" and "--force-group-allocation" in args:
                continue
            lld = ["--flavor", "ld.lld"] if "lld" in who else []
            if lld and ("-Ur" in args or any("=" in a for a in args)):
                run(*command, "-o", "other-u.o", *args, *inputs, failure="unknown argument")
                run(*static_link(ref), *lld, "-o", "bad.o", *args, *inputs, failure="LLD")
                continue
            run(*command, "-o", "other-u.o", *args, *inputs)
            if lld:
                run(*static_link(ref), *lld, "-o", "lean-lld.o", *args, *inputs)
            require(table("other-u.o") == table("lean-lld.o" if lld else "lean.o"), (who, args, mine, table("other-u.o")))
    require(shapes["-r"] == shapes["-Ur"], shapes)
    require(len({str(s) for s in shapes.values()}) == len(shapes)-1, shapes)
    run(*static_link(ref), "-o", "bad.o", "-e", "0", "--unique=plain", *inputs, failure="--unique")


ARCH = """
extern int counter;
static int local[4] = {1, 2, 3, 4};
const char *name(void) { return "text"; }
int work(int i) { counter += local[i & 3]; return counter; }
"""


def machines(ref, partial):
    """Fields, addends and symbols on other 64-bit machines, against LLD."""
    lld = shutil.which("ld.lld")
    if not lld:
        return
    for target in ("aarch64", "riscv64", "loongarch64", "powerpc64le"):
        for name, source in (("a", ARCH), ("b", "int counter = 3; int work(int); int go(void) { return work(1); }")):
            Path(name + ".c").write_text(source)
            run(os.getenv("CLANG") or "clang", f"--target={target}-linux-gnu", "-ffreestanding", "-O1", "-c", name + ".c")
        combine(ref, "lean.o", "a.o", "b.o")
        run(lld, "-r", "-o", "other.o", "a.o", "b.o")
        images = []
        for obj in ("lean.o", "other.o"):
            run(lld, "-e", "go", "-o", "image", obj)
            table = run("readelf", "-sW", "image")
            images.append({m[2] for m in re.finditer(r"(FUNC|OBJECT)\s+GLOBAL.*\s(\w+)$", table, re.M)})
        require(images[0] == images[1] == {"counter", "work", "go", "name"}, (target, images))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve(strict=True)
    bald = args.bald and args.bald.resolve(strict=True)
    statics = static_producers(bald)
    partial = dict(statics)
    final = {"gnu": ["-fuse-ld=bfd"]}
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
            final["bald"] = ["-B", str(Path("bin").absolute())]
        if lld := shutil.which("ld.lld"):
            partial["lld"] = [lld]
            final["lld"] = ["-fuse-ld=lld"]
        programs(ref, partial, final)
        freestanding(ref, partial, statics)
        options(ref, partial)
        commons(ref, partial)
        separate(ref, partial)
        machines(ref, partial)
    print("Lean -r output, relinked by every linker, and options passed")


if __name__ == "__main__":
    main()
