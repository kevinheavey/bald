"""Give sections addresses of their own with -Ttext and its relatives, in every linker."""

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
    ("-Tbss=0x10000 -Ttext=0x700000", {".bss": 0x10000, ".text": 0x700000}),
    ("--image-base=0x8000 -Ttext=0x10000 -Tdata=0x20000 -Tbss=0x30000", {".text": 0x10000, ".data": 0x20000, ".bss": 0x30000}),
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
    if who[0] == "lld" and "-Tbss=0x10000" in options:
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
        for test in (low, ranks, hosted):
            test(bench)
    print("The Lean linker, GNU ld, LLD and Bald put sections where the command says")


if __name__ == "__main__":
    main()
