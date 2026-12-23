"""Link small programs with PeLinkFlatMain, which joins the parts of the shared
core that a PE linker needs, then run them in this process's own memory.

The same sources built for Linux give the expected results. LLD's map file
says which library members and sections belong in the image."""

import ctypes
import multiprocessing
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from link_reference_tools import require, run

FLAT = Path(os.environ["LEAN_PATH"], "PeLinkFlatMain")
LLD = Path(os.environ["LLD_DIR"], "lld-link")
CLANG = shutil.which("clang") or shutil.which("clang-18")
GCC = shutil.which("x86_64-w64-mingw32-gcc")
AR = shutil.which("llvm-ar") or shutil.which("llvm-ar-18")
BASE = 0x210000000
INPUTS = range(-3, 40, 7)

SOURCES = {
    # Calls across two libraries that need each other, tentative storage,
    # pointers in data, a missing weak function and code that nothing uses.
    "main.c": """
extern int twice(int), shared(int), chain(int);
#if defined __clang__ || !defined _WIN32
extern int missing(int) __attribute__((weak));
#else
enum { missing };  // MinGW GCC makes this an ordinary undefined symbol.
#endif
extern int present(int) __attribute__((weak));
int tentative[3]; int small; int table[4] = {1, 2, 3, 4}; int *slot = &table[2];
static int (*const calls[])(int) = {twice, shared, chain}; int (*volatile indirect)(int);
int unused(int x) { return x * 9 + table[0]; }
int present(int x) { return x ^ 5; }
__attribute__((sysv_abi)) int run(int x) {
    int sum = *slot + (missing ? 1000 : 0) + (present ? present(x) : 0);
    for (int i = 0; i < 3; i++) { indirect = calls[i]; sum = sum * 3 + indirect(x + i); }
    tentative[1] += x; small = tentative[1];
    return sum + small;
}""",
    "twice.c": "extern int add(int, int); int tentative[5]; int twice(int x) { tentative[4]++; return add(x, x) + tentative[4]; }\n"
               "int extra(int x) { return x + 7; }",
    "add.c": "extern int extra(int); int small; int add(int a, int b) { return a + extra(b) + small; }",
    "chain.c": "static const char text[] = \"chained\"; int chain(int x) { return text[(unsigned)x % 7]; }",
    "never.c": "extern int nowhere(void); int never(void) { return nowhere(); }",
    # Two copies of each inline function, template and inline variable.
    "one.cpp": """
template <class T> __attribute__((noinline)) T pick(T a, T b) { static T calls; return a > b ? a + ++calls : b; }
inline int counter = 10; __attribute__((noinline)) inline int bump(int x) { return counter += x; }
inline int nobody() { return 99; } int (*keep)() = nobody;
extern "C" int other(int); extern "C" int shared(int x) { return pick(x, 4) + bump(x) + other(x); }""",
    "two.cpp": """
template <class T> __attribute__((noinline)) T pick(T a, T b) { static T calls; return a > b ? a + ++calls : b; }
inline int counter = 10; __attribute__((noinline)) inline int bump(int x) { return counter += x; }
extern "C" int other(int x) { return pick(x, 9) - bump(1); }""",
}
LIBRARIES = {"left.lib": ["twice", "never"], "right.lib": ["add", "chain"]}


def flat(*args, failure=None):
    """The entry point, and each global symbol's address and file."""
    text = run(FLAT, f"/base:{BASE}", *args, failure=failure)
    if failure:
        return None
    entry, *rows = text.splitlines()
    return int(entry), {name: (int(address), path) for address, name, path in (r.split("\t") for r in rows)}


def execute(image, entry, send):
    """Map the image where it was linked and call it."""
    data = Path(image).read_bytes()
    libc = ctypes.CDLL(None, use_errno=True)
    libc.mmap.restype = ctypes.c_void_p
    libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_long]
    # Readable, writable and executable; private, fixed and anonymous.
    start = BASE + 4096
    require(libc.mmap(start, len(data), 7, 0x02 | 0x10 | 0x20, -1, 0) == start, "mmap")
    ctypes.memmove(start, data, len(data))
    call = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.c_int)(entry)
    send.send([call(x) for x in INPUTS])


def results(image, entry):
    # Bad code should end the child and not the test.
    receive, send = multiprocessing.Pipe(False)
    child = multiprocessing.Process(target=execute, args=(image, entry, send))
    child.start()
    send.close()
    try:
        return receive.recv()
    except EOFError:
        child.join()
        raise AssertionError(f"{image} ended with {child.exitcode}") from None
    finally:
        child.join()


def lld_symbols(*args):
    """The file of each global symbol that LLD kept."""
    run(LLD, "/entry:run", "/subsystem:console", "/nodefaultlib", "/map:lld.map", "/out:lld.exe", *args)
    text = Path("lld.map").read_text().split("Publics by Value")[1].split("entry point")[0]
    return {name: where for name, where in re.findall(r"^ \w{4}:\w{8} +(\S+) +\w{16} +(\S+)$", text, re.MULTILINE)}


def same_choice(ours, theirs):
    """Compare names and files. LLD drops the directory and extension of a
    library, and gives no file for tentative and absolute symbols."""
    names = {n: "" if theirs.get(n) == "<common>" else re.sub(r"^.*/|\.lib\((.*)\)$", lambda m: f":{m[1]}" if m[1] else "", w)
             for n, (address, w) in ours.items() if address}
    wanted = {n: "" if w == "<common>" else w for n, w in theirs.items() if w != "<absolute>"}
    require(names == wanted, sorted(set(names.items()) ^ set(wanted.items())))


def objects(name, compiler, *flags):
    out = Path(name)
    out.mkdir()
    for source in SOURCES:
        run(compiler, *flags, "-O1", "-ffunction-sections", "-fdata-sections", "-fcommon", "-fno-exceptions",
            "-fno-threadsafe-statics", *(["-std=c++17"] if source.endswith("pp") else []), "-c", source,
            "-o", str(out / f"{Path(source).stem}.obj"))
    for library, members in LIBRARIES.items():
        run(AR, "rcs", str(out / library), *(str(out / f"{m}.obj") for m in members))
    return [str(out / n) for n in ("main.obj", "one.obj", "two.obj", "right.lib", "left.lib")]


def native():
    run(CLANG, "-shared", "-fPIC", "-O1", "-fcommon", "-fno-exceptions", "-fno-threadsafe-statics", "-w", "-o", "native.so",
        *(s for s in SOURCES if s != "never.c"))
    call = ctypes.CDLL("./native.so").run
    return [call(x) for x in INPUTS]


def programs():
    expected = native()
    builds = {"msvc": (CLANG, "--target=x86_64-windows-msvc"), "gnu": (CLANG, "--target=x86_64-windows-gnu"), "gcc": (GCC,)}
    for name, command in builds.items():
        files = objects(name, *command)
        Path("args.rsp").write_text(" ".join(f'"{f}"' for f in files))
        out = f"/out:{name}.bin"
        for flags in ([], ["/opt:noref"], ["/include:chain", "/include:never", "/opt:noref", f"{name}/nowhere.obj"]):
            if flags and flags[-1].endswith("obj"):
                Path("nowhere.c").write_text("int nowhere(void) { return 3; }")
                run(*command, "-c", "nowhere.c", "-o", flags[-1])
            entry, symbols = flat(out, "/entry:run", *flags, "@args.rsp")
            require(symbols["run"][0] == entry, "entry point")
            require(results(f"{name}.bin", entry) == expected, (name, flags, expected))
            # LLD wants the option that turns off folding too.
            lld = [*flags, "/opt:noicf"] if flags else ["/opt:ref,noicf"]
            same_choice(symbols, lld_symbols(*lld, *files))
        require("unused" in symbols and "never" in symbols, "/opt:noref")
        entry, symbols = flat(out, "/entry:run", *files)
        # GCC's function sections are not COMDAT, so they always stay.
        require(("unused" in symbols) == (name == "gcc") and "never" not in symbols, "dead code")
        whole = [f for f in files if not f.endswith("left.lib")]
        flat(out, "/entry:run", *whole, f"/wholearchive:{name}/left.lib", failure="undefined symbol nowhere")
        flat(out, "/entry:run", *files[:-1], failure="undefined symbol twice")
        flat(out, "/entry:run", *files, files[0], failure="duplicate symbol")


def selections():
    """Each way for COMDAT groups to compete, and associative sections."""
    def build(name, text):
        Path(f"{name}.s").write_text(text)
        run(CLANG, "--target=x86_64-windows-msvc", "-c", f"{name}.s", "-o", f"{name}.obj")
        return f"{name}.obj"

    def group(name, kind, data, extra=""):
        return build(name, f'.section .data$x,"dw",{kind},x\n.globl x\nx: {data}\n{extra}')

    start = build("start", ".globl run\nrun: movl x(%rip), %eax\nret\n")
    longer = ".long 1\n.long 2"
    cases = [("discard", ".long 1", ".long 2", 1), ("discard", ".long 1", longer, 1), ("same_size", ".long 1", ".long 2", 1),
             ("same_size", ".long 1", longer, None), ("same_contents", ".long 1", ".long 1", 1),
             ("same_contents", ".long 1", ".long 2", None), ("largest", ".long 3", longer, 1),
             ("largest", longer, ".long 3", 1), ("one_only", ".long 1", ".long 1", None)]
    for kind, first, second, value in cases:
        # Each copy brings a section that must live and die with it.
        files = [start, *(group(n, kind, d, f'.section .rdata$a,"dr",associative,x\n.ascii "from {n}"\n')
                          for n, d in (("first", first), ("second", second)))]
        if value is None:
            flat("/entry:run", *files, failure="duplicate symbol x")
            run(LLD, "/entry:run", "/subsystem:console", "/nodefaultlib", "/out:lld.exe", *files, failure="duplicate symbol: x")
            continue
        entry, symbols = flat("/entry:run", *files)
        require(results("out.bin", entry) == [value] * len(INPUTS), (kind, first, second))
        same_choice(symbols, lld_symbols("/opt:ref,noicf", *files))
        for image in ("out.bin", "lld.exe"):
            kept = re.findall(rb"from (\w+)", Path(image).read_bytes())
            require(kept == [symbols["x"][1].removesuffix(".obj").encode()], (kind, image, kept))
    # Clang and GCC ask for different things of the same group of the C++ library.
    # The assembler of GCC also rounds sizes up, so the size before that counts.
    for kinds in (("discard", "same_size"), ("same_size", "discard")):
        files = [start, *(group(n, k, ".long 1") for n, k in zip(("first", "second"), kinds))]
        entry, symbols = flat("/entry:run", *files)
        require(results("out.bin", entry) == [1] * len(INPUTS), kinds)
        same_choice(symbols, lld_symbols("/opt:ref,noicf", "/lldmingw", *files))
        flat("/entry:run", *files[:2], group("second", kinds[1], longer), failure="duplicate symbol x")
    # An object can ask for a name in its .drectve section.
    asks = build("asks", '.globl run\nrun: ret\n.section .drectve,"yn"\n.ascii " /INCLUDE:\\"wanted\\" "\n')
    run(AR, "rcs", "wanted.lib", build("wanted", '.section .text$w,"xr",discard,wanted\n.globl wanted\nwanted: ret\n'))
    _, symbols = flat("/entry:run", asks, "wanted.lib")
    same_choice(symbols, lld_symbols("/opt:ref,noicf", asks, "wanted.lib"))
    require(set(symbols) == {"run", "wanted"}, symbols)


def main():
    if not (CLANG and GCC and AR and LLD.exists()):
        sys.exit("Clang, MinGW GCC, llvm-ar and LLD are needed")
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        for name, text in SOURCES.items():
            Path(name).write_text(text)
        programs()
        selections()
    print("linked and ran programs from three compilers, and compared COMDAT choices with LLD")


if __name__ == "__main__":
    main()
