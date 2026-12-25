"""Place sections with -Ttext and its relatives, or without pages of their own with -n and -N, in every linker."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import chdir
from pathlib import Path
import re
import subprocess
import tempfile

from link_reference_tools import require, run
from system_link import Bench

# The exit status is 3 if every section has its contents and .bss is zero.
START = """
.globl _start
_start: lea r(%rip), %rsi
 mov d(%rip), %rax
 add b(%rip), %rax
 add (%rsi), %rax
 mov f(%rip), %rcx
 lea -9(%rax,%rcx), %edi
 mov $60, %eax
 syscall
.section .rodata
.balign 16
r: .quad 1
.section .foo, "aw"
f: .quad 9
.data
.balign 32
.globl d
d: .quad 2
.bss
.balign 16
b: .zero 64
.section .note.GNU-stack, "", @progbits
"""
SCRIPT = """SECTIONS {
  . = 0x10000; .text : { *(.text) }
  . = 0x20000; .rodata : { *(.rodata) } .data : { *(.data .foo) } data_end = .; .bss : { *(.bss) }
}"""
# Options, and what they ask of the sections. An address moves up to the alignment of the contents.
# GNU ld writes such a section from the address itself, with padding. None: the link fails.
CASES = [
    ("-Ttext=0x500000", {".text": 0x500000}),
    ("-Ttext 500000", {".text": 0x500000}),
    ("-Ttext=0x500123", {".text": 0x500123}),
    ("-Tdata=0x700000", {".data": 0x700000}),
    ("-Tdata=0x700128", {".data": 0x700140}),
    ("-Tbss=0x900000", {".bss": 0x900000}),
    ("-Tbss=0x20000 -Ttext=0x700000", {".bss": 0x20000, ".text": 0x700000}),
    ("--image-base=0x18000 -Ttext=0x20000 -Tdata=0x30000 -Tbss=0x40000", {".text": 0x20000, ".data": 0x30000, ".bss": 0x40000}),
    ("-Ttext=0x300000 -Tdata=0x280000", {".text": 0x300000, ".data": 0x280000}),
    ("--section-start=.foo=0x500000", {".foo": 0x500000}),
    ("--section-start .rodata=500000", {".rodata": 0x500000}),
    ("--section-start=.nope=0x100", {}),
    ("-Ttext=0x500000 -Ttext=0x600000", {".text": 0x600000}),
    ("--section-start=.foo=0x500000 --section-start=.foo=0x600000", {".foo": 0x600000}),
    ("-Ttext=0x500000 --gc-sections", {".text": 0x500000}),
    ("-Ttext=0x500000 --build-id", {".text": 0x500000}),
    ("-Ttext=0x500000 -pie --no-dynamic-linker", {".text": 0x500000}),
    ("-Tdata=0x500000 -pie --no-dynamic-linker", {".data": 0x500000}),
    ("-Tbss=0x500000 -pie --no-dynamic-linker", {".bss": 0x500000}),
    ("-T script -Ttext=0x18000", {".text": 0x18000, ".rodata": 0x20000}),
    ("-T script -Tdata=0x50000", {".text": 0x10000, ".data": 0x50000}),
    ("-Ttext=0x401000 -Tdata=0x401000", None),
    ("-Ttext=0x401000 --section-start=.rodata=0x401008", None),
    ("-T script -Tdata=0x10008", None),
    ("-Ttext=text", None),
    ("--section-start=.text", None),
    ("--section-start=.text=text", None),
]


def sections(path):
    """The address and size of each section."""
    rows = re.findall(r"\] (\.\S+) +\w+ +(\w+) \w+ (\w+)", run("readelf", "-SW", path))
    return {name: (int(at, 16), int(size, 16)) for name, at, size in rows}


def loads(path):
    """The address, file offset, sizes and permissions of each load."""
    rows = re.findall(r"LOAD +0x(\w+) 0x(\w+) 0x\w+ 0x(\w+) 0x(\w+) (...)", run("readelf", "-lW", path))
    return [(int(at, 16), int(offset, 16), int(stored, 16), int(size, 16), flags) for offset, at, stored, size, flags in rows]


def commands(bench):
    """Each linker with the mode whose rules it follows."""
    out = {("reference", False): [bench.linkers["reference"]], ("reference", True): [bench.linkers["reference"], "--flavor", "ld.lld"],
           ("gnu", False): [bench.linkers["gnu"]], ("lld", True): [bench.linkers["lld"]]}
    for name in ("ld.bfd", "ld.lld"):
        Path(name).symlink_to(bench.linkers["bald"])
        out["bald", name == "ld.lld"] = [Path(name).absolute()]
    return out


def place(who, command, number, options, expect):
    if who[0] == "gnu" and "--image-base" in options:
        return  # It is new in version 2.44.
    if who[0] == "lld" and "-Tbss=0x20000" in options:
        return  # Since version 22, an address below the image base is an error.
    out = Path(f"{who[0]}{int(who[1])}.{number}")
    p = subprocess.run([*command, "start.o", "-o", out, *options.split()], text=True, capture_output=True, timeout=30)
    require((p.returncode != 0) == (expect is None), (who, options, p.returncode, p.stderr))
    if expect is None:
        return
    found, segments = sections(out), loads(out)
    for name, wanted in expect.items():
        at, size = found[name]
        require(at <= wanted < at+size and (at == wanted or who[0] != "reference"), (who, options, name, found))
    require(segments == sorted(segments) or who[0] == "lld", (who, options, segments))
    if who[0] == "reference":
        # The headers are in memory, unless the script leaves no room for them.
        require((segments[0][1] == 0) == ("script" not in options), (options, segments))
        require(not any("W" in s[4] and "E" in s[4] for s in segments), (options, segments))
    require(subprocess.run([out.absolute()], timeout=10).returncode == 3, (who, options, segments))


def low(bench):
    """Addresses that Linux does not map: a boot sector, a reset vector and the upper half of the address space."""
    Path("reset.s").write_text(".code32\n.globl _start\n_start: nop\n.section .reset, \"ax\"\nreset: jmp _start\n.data\n.long 5\n"
                               '.section .note.GNU-stack, "", @progbits\n')
    run("gcc", "-c", "reset.s", "-o", "reset.o")
    wanted = {"-Ttext=0": {".text": 0}, "-Ttext=0x7c00": {".text": 0x7c00}, "-Ttext=0xffffffff80000000": {".text": 0xffffffff80000000},
              "-Ttext=0xfffe0000 --section-start=.reset=0xfffffff0": {".text": 0xfffe0000, ".reset": 0xfffffff0}}
    for options, expect in wanted.items():
        for who in ("reference", "gnu"):
            run(bench.linkers[who], "reset.o", "-o", "reset", *options.split())
            found = sections("reset")
            require(all(found[n][0] == at for n, at in expect.items()), (who, options, found))
            # The other sections stay near the first, so that a flat copy of the image is small.
            require(abs(found[".data"][0]-found[".text"][0]) < 0x10000, (who, options, found))


def ranks(bench):
    """In LLD, -Ttext wins over --section-start in any order. In GNU ld the last one does."""
    for who, command in bench.modes.items():
        for options, gnu in (("--section-start=.text=0x600000 -Ttext=0x500000", 0x500000), ("-Ttext=0x500000 --section-start=.text=0x600000", 0x600000)):
            run(*command, "start.o", "-o", "ranked", *options.split())
            require(sections("ranked")[".text"][0] == (0x500000 if who[1] else gnu), (who, options))


PATCH = """
.globl _start
_start: movb $3, patched+1(%rip)
patched: mov $1, %edi
 mov $60, %eax
 syscall
.data
.quad 5
.section .note.GNU-stack, "", @progbits
"""
# Options, and whether -lf then finds the archive (a), the library (l) or nothing (n), in GNU ld's and LLD's mode.
SEARCH = [
    ("-n -lf", "a", "a"), ("-N -lf", "a", "a"), ("-lf -n", "l", "l"), ("-n -Bdynamic -lf", "l", "l"), ("-N --no-omagic -lf", "a", "a"),
    ("--no-omagic -lf", "l", "l"), ("-n lib/libf.so", "n", "n"), ("-n -Bdynamic lib/libf.so", "l", "l"),
]


def close(bench):
    """Without pages for each kind of section, the image has no headers and starts early in the file."""
    Path("patch.s").write_text(PATCH)
    run("gcc", "-c", "patch.s", "-o", "patch.o")
    Path("lib").mkdir()
    Path("f.s").write_text('.globl f\nf: ret\n.section .note.GNU-stack, "", @progbits\n')
    Path("g.s").write_text('.globl g\ng: jmp f@PLT\n.section .note.GNU-stack, "", @progbits\n')
    for name in "fg":
        run("gcc", "-c", f"{name}.s", "-o", f"{name}.o")
    run("gcc", "-shared", "-nostdlib", "f.o", "-o", "lib/libf.so")
    run("ar", "rcs", "lib/libf.a", "f.o")
    out = Path("close").absolute()

    def link(command, *args):
        p = subprocess.run([*command, *args, "-o", out], text=True, capture_output=True, timeout=30)
        return p.returncode == 0

    def status():
        return subprocess.run([out], timeout=10).returncode

    for who, command in bench.modes.items():
        own = who[0] == "reference"
        for options in ("-n", "-N", "--nmagic", "--omagic", "-n -N", "-N -n", "-n -Ttext=0x500000", "-N -Ttext=0x500000", "-n -T script", "-N -T script",
                        "-n -pie --no-dynamic-linker", "-N -pie --no-dynamic-linker"):
            require(link(command, *options.split(), "start.o"), (who, options))
            found, segments = sections(out), loads(out)
            # Bald loads the headers of a PIE in LLD's mode.
            headed = who == ("bald", True) and "-pie" in options
            require((headed or all(s[1] != 0 for s in segments)) and segments[0][1] < 0x2000, (who, options, segments))
            # The last option decides. In LLD, -N always wins.
            words = [w for w in options.split() if "magic" in w or w in ("-n", "-N")]
            both = words[-1] in ("-N", "--omagic") or who[1] and "-N" in words
            text, = [s[4] for s in segments if s[0] <= found[".text"][0] < s[0]+s[3]]
            require("E" in text and ("W" in text) >= both, (who, options, segments))
            if own:
                require(("W" in text) == both and segments[-1][1] < 0x3000, (options, segments))
            # Linux can't start some of the files, as pages overlap or an offset does not fit.
            if own or who[0] == "bald" and "script" not in options:
                require(status() == 3, (who, options, segments))
        # -N makes code writable, and puts data right behind it.
        require(link(command, "-N", "patch.o") and status() == 3, who)
        found = sections(out)
        require(found[".data"][0]-found[".text"][0] < 64, (who, found))
        for options in ("", "-N --no-omagic", *(["-n --no-nmagic", "-n"] if own else [])):
            require(link(command, *options.split(), "patch.o") and status() < 0, (who, options))
        # A boot sector.
        require(link(command, "-N", "-Ttext=0x7c00", "reset.o", *(["--image-base=0"] if who[1] else [])), who)
        found = sections(out)
        require(found[".text"][0] == 0x7c00 and 0x7c00 < found[".data"][0] < 0x7c40, (who, found))
        for options, gnu, lld in SEARCH:
            kind = "n" if not link(command, "-shared", "-Llib", "g.o", *options.split()) else "l" if "NEEDED" in run("readelf", "-dW", out) else "a"
            require(kind == (lld if who[1] else gnu), (who, options, kind))
    # The loader could not find the headers of a dynamic program. LLD writes one that crashes.
    for option in ("-n", "-N"):
        for command in ([bench.linkers["reference"]], [bench.linkers["reference"], "--flavor", "ld.lld"], [bench.linkers["gnu"]]):
            require(not link(command, option, "-pie", "--dynamic-linker=/lib64/ld-linux-x86-64.so.2", "start.o"), (command, option))
    for options in (["--no-omagic"], ["--no-nmagic"], ["-n", "--no-omagic"]):
        require(link(bench.modes["reference", False], *options, "start.o") and loads(out)[0][1] == 0 and status() == 3, options)


LIBC = """
#include <stdio.h>
#include <stdlib.h>
static __thread volatile int t = 5, u; int d = 7, z[100]; const char *names[] = {"x", "y"};
extern char __executable_start[], etext[], edata[], end[];
__attribute__((constructor)) static void first(void) { u = 8; }
int main(void) {
    int *p = malloc(4); *p = 1;
    printf("%d %d %d %d %s %d %d\\n", t, u, d, z[3], names[1], *p, end > (char *)z && edata >= (char *)&d);
    return 0;
}
"""


def hosted(bench):
    """Programs with a C library, whose tables stay where the loader finds them."""
    Path("libc.c").write_text(LIBC)
    run("gcc", "-O1", "-fno-pie", "-c", "libc.c", "-o", "fixed.o")
    run("gcc", "-O1", "-fPIE", "-c", "libc.c", "-o", "moves.o")
    names = ("-Ttext", "-Tdata", "-Tbss", "--section-start=.tdata", "--section-start=.dynamic", "--section-start=.eh_frame")
    # The C library looks for the headers. GNU ld cannot link this either.
    for option in ("-n", "-N"):
        bench.link("reference", Path("bad"), "gcc", "-static", "fixed.o", f"-Wl,{option}", failure="no room for the headers")

    def link(job):
        number, (kind, name) = job
        if name.endswith(".dynamic") and kind == "-static":
            return
        out = Path(f"libc.{number}")
        bench.link("reference", out, "gcc", kind, "moves.o" if "pie" in kind and kind != "-no-pie" else "fixed.o", f"-Wl,{name}=0x900000")
        p = subprocess.run([out.absolute()], text=True, capture_output=True, timeout=10)
        require((p.returncode, p.stdout) == (0, "5 8 7 0 y 1 1\n"), (kind, name, p))
        section = name.split("=")[1] if "=" in name else name.replace("-T", ".")
        require(sections(out)[section][0] >= 0x900000, (kind, name, sections(out)))
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(link, enumerate((k, n) for k in ("-no-pie", "-static", "-pie", "-static-pie") for n in names)))


def shifted(bench):
    """An image that can move, but starts at another address than zero. GNU ld then writes a PIE that stays there."""
    Path("own.c").write_text("static __thread int t = 4; int d = 5, *at = &d; int own(void) { return t+++*at; }\n")
    Path("uses.c").write_text("int own(void); int main(void) { return own()+own(); }\n")
    for name in ("own", "uses"):
        run("gcc", "-O1", "-fPIC", "-c", f"{name}.c", "-o", f"{name}.o")
    for (who, lld), command in bench.modes.items():
        base = "--image-base=0x700000" if lld or who != "gnu" else "-Ttext-segment=0x700000"
        for kind in ("-pie", "-static-pie", "-shared"):
            Path("libown.so").unlink(missing_ok=True)
            file = "libown.so" if kind == "-shared" else "shifted"
            argv = bench.argv("gcc", kind, "own.o", *([] if kind == "-shared" else ["uses.o"]), "-o", file)
            if kind == "-static-pie" and who == "reference":
                run(*command, *argv, base, failure="--image-base is not supported for a static PIE")
                continue
            run(*command, *argv, base)
            fixed = kind != "-shared" and not lld
            require(("EXEC" if fixed else "DYN") in run("readelf", "-h", file) and loads(file)[0][0] == 0x700000, (who, lld, kind, loads(file)))
            if kind == "-shared":
                run("gcc", "uses.o", "./libown.so", "-o", "shifted")
            # The startup code of a static PIE takes the address of its first byte for the distance that it moved.
            if kind != "-static-pie":
                require(subprocess.run(["./shifted"], timeout=10).returncode == 19, (who, lld, kind))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    args = parser.parse_args()
    bench = Bench(args.reference.resolve(strict=True), args.bald.resolve(strict=True))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        Path("start.s").write_text(START)
        Path("script").write_text(SCRIPT)
        run("gcc", "-c", "start.s", "-o", "start.o")
        bench.modes = commands(bench)
        jobs = [(who, command, i, options, expect) for who, command in bench.modes.items() for i, (options, expect) in enumerate(CASES)]
        with ThreadPoolExecutor(4) as pool:
            list(pool.map(lambda job: place(*job), jobs))
        for test in (low, ranks, close, hosted, shifted):
            test(bench)
    print("The Lean linker, GNU ld, LLD and Bald put sections where the command says, and leave out pages and headers")


if __name__ == "__main__":
    main()
