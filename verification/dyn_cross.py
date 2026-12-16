"""Versioned Bald links checked against little-endian 64-bit Linux loaders."""
import argparse
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

# triple prefix, QEMU name, glibc interpreter, system call and register ABI
TARGETS = {
    "aarch64": ("aarch64", "ld-linux-aarch64.so.1", "svc 0", "x8", "x0", "x1", "x2"),
    "riscv64": ("riscv64", "ld-linux-riscv64-lp64d.so.1", "ecall", "a7", "a0", "a1", "a2"),
    "loongarch64": ("loongarch64", "ld-linux-loongarch-lp64d.so.1", "syscall 0", "$a7", "$a0", "$a1", "$a2"),
    "powerpc64le": ("ppc64le", "ld64.so.2", "sc", "r0", "r3", "r4", "r5"),
}
HEADER = """
typedef unsigned long U;
extern char __ehdr_start[] __attribute__((visibility("hidden")));
"""
PROVIDER = HEADER + """
U original = 11, current = 31;
__asm__(".symver original,item@V1,remove");
__asm__(".symver current,item@@V2,remove");
U base(void) { return (U)__ehdr_start; }
"""
ROOT = HEADER + """
extern U old, item;
__asm__(".symver old,item@V1");
extern U base(void);
static U local = 13;
U *volatile slots[] = { &old, &item, &local, &item + 1 };
__attribute__((noreturn)) void _start(void) {
    U out[] = { (U)__ehdr_start, base(), (U)slots, (U)slots[0], (U)slots[1],
                (U)slots[2], (U)slots[3], *slots[0], item, *slots[2] };
    register U nr __asm__("NR") = WRITE;
    register U first __asm__("FIRST") = 1;
    register U buf __asm__("BUF") = (U)out;
    register U len __asm__("LEN") = sizeof(out);
    __asm__ volatile("CALL" : "+r"(first) : "r"(nr), "r"(buf), "r"(len) : "memory", "cc");
    nr = EXIT;
    first = 0;
    __asm__ volatile("CALL" : : "r"(first), "r"(nr) : "memory");
    __builtin_unreachable();
}
"""


def build(work, linker, compiler, arch, sysroots):
    qemu, interp, call, nr, a, b, c = TARGETS[arch]
    code = ROOT
    for old, new in zip(("CALL", "NR", "FIRST", "BUF", "LEN", "WRITE", "EXIT"),
                        (call, nr, a, b, c, "4" if call == "sc" else "64", "1" if call == "sc" else "93")):
        code = code.replace(old, new)
    triple = arch + "-linux-gnu"
    work.mkdir()
    for name, src in [("lib", PROVIDER), ("main", code)]:
        subprocess.run([compiler, "--target=" + triple, "-O2", "-fPIC", "-ffreestanding",
                        "-fno-stack-protector", "-x", "c", "-c", "-", "-o", name + ".o"],
                       input=src, text=True, cwd=work, check=True)
    (work / "versions").write_text("V1 {}; V2 {} V1;\n")
    (work / "ld.lld").symlink_to(linker)
    cmd = ["./ld.lld", "--no-incremental", "-z", "now", "--hash-style=both"]
    subprocess.run([*cmd, "-shared", "lib.o", "-soname", "libv.so", "-o", "libv.so",
                    "--version-script=versions"], cwd=work, check=True)
    subprocess.run([*cmd, "-pie", "-e", "_start", "main.o", "libv.so", "-o", "main",
                    "--dynamic-linker=/lib/" + interp], cwd=work, check=True)
    if sysroots:
        emulator = sysroots / "bin" / ("qemu-" + qemu)
        out = subprocess.check_output([emulator, "-L", sysroots / triple,
                                       "-E", "LD_LIBRARY_PATH=.", "./main"], cwd=work)
        root, lib, start, *slots, old, new, local = struct.unpack("<10Q", out)
        if (old, new, local) != (11, 31, 13) or slots[1] + 8 != slots[3] or slots[0] == slots[1]:
            raise RuntimeError(f"{arch} incorrect loaded symbols")
        (work / "live").write_text(" ".join(map(str, [root, lib, start - root, *slots])))
    return work


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--clang", default=os.environ.get("CLANG") or shutil.which("clang-22") or "clang")
    parser.add_argument("--sysroots", type=Path, help="directory with bin/qemu-* and <triple>/lib/")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        cases = [build(Path(d) / arch, args.linker.resolve(), args.clang, arch, args.sysroots)
                 for arch in TARGETS]
        subprocess.run(["lean", "-DwarningAsError=true", "--run", "verification/DynCrossReplay.lean",
                        *cases], check=True)
        print(f"Checked {len(cases)} versioned PIEs" + (" and 16 glibc slots" if args.sysroots else ""))


if __name__ == "__main__":
    main()
