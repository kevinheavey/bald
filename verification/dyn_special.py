"""Link ELFv1 descriptors and SPARC V9 stubs, then replay their dynamic records."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


TARGETS = {
    "ppc": ("powerpc64", "ppc64", "powerpc64-linux-gnu/lib/ld64.so.1"),
    "sparc": ("sparcv9", "sparc64", "sparc64-linux-gnu/lib64/ld-linux.so.2"),
    "big": ("sparcv9", "sparc64", "sparc64-linux-gnu/lib64/ld-linux.so.2"),
}

# A separately assembled oracle for all six SPARC patch shapes.
PATCHES = """
.text
  ba,a,pt %icc, .-4
  ba,a .+0x100000
  sethi %hi(0x1804080),%g1
  jmpl %g1+%lo(0x1804080),%g0
  mov %o7,%g1
  call .-0xeffffc
  mov %g1,%o7
  sethi %hh(0x40012345678),%g1
  sethi %lm(0x40012345678),%g5
  sllx %g1,32,%g1
  or %g5,%lo(0x40012345678),%g5
  jmpl %g1+%g5,%g0
  sethi %hh(0x40112345678),%g1
  sethi %lm(0x40112345678),%g5
  or %g1,%hm(0x40112345678),%g1
  or %g5,%lo(0x40112345678),%g5
  sllx %g1,32,%g1
  jmpl %g1+%g5,%g0
"""


SOURCES = {
    "ppcmain": """
.abiversion 1
.section ".opd","aw"
.globl _start
.type _start,@function
_start:
 .quad .Lmain,.TOC.@tocbase,0
.text
.Lmain:
 stdu 1,-128(1)
 bl external
 nop
 bl external
 nop
 li 0,1
 sc
""",
    "ppclib": """
.abiversion 1
.section ".opd","aw"
.globl external
.type external,@function
external:
 .quad .Lext,.TOC.@tocbase,0x123456780000abcd
.text
.Lext:
 ld 3,.Lanswer@toc(2)
 blr
.section ".toc","aw"
.Lanswer:
 .quad 71
""",
    "sparcmain": """
.text
.globl _start
_start:
 call external
 nop
 mov 1,%g1
 ta 0x6d
""",
    "sparclib": """
.text
.globl external
.type external,@function
external:
 retl
 mov 71,%o0
""",
}


def large_sources():
    # Call both sides of the small/large transition and the ends of both
    # large groups. Each of the 32,925 imports has a distinct address.
    increments = {32763: 5, 32764: 13, 32923: 22, 32924: 31}
    caller = [".text", ".globl _start", "_start:", " ba .Lsplit", " clr %o0"]
    provider = [".text"]
    for i in range(32925):
        if i == 32763:
            caller.append(".Lsplit:")
        if i == 32923:
            caller.append(".Ltail:")
        caller.extend([f" call ext{i}", " nop"])
        if i == 32764:
            caller.extend([" ba .Ltail", " nop"])
        provider.extend([f".globl ext{i}", f".type ext{i},@function", f"ext{i}:",
                         " retl", f" add %o0,{increments.get(i, 0)},%o0"])
    caller.extend([" mov 1,%g1", " ta 0x6d"])
    return {"bigmain": "\n".join(caller) + "\n", "biglib": "\n".join(provider) + "\n"}


def run(linker, root, qemu_dir=None, runtime_root=None):
    mc = os.environ.get("LLVM_MC") or shutil.which("llvm-mc")
    if not mc and os.environ.get("LLVM_CONFIG"):
        mc = Path(os.environ["LLVM_CONFIG"]).with_name("llvm-mc")
    if not mc:
        raise SystemExit("set LLVM_MC to an llvm-mc with PowerPC and SPARC backends")
    ld = [linker.resolve(), "--flavor", "ld.bfd", "--hash-style=sysv"]

    def assemble(triple, name, source):
        subprocess.run([mc, "-triple=" + triple, "-filetype=obj", "-o", root / (name + ".o")],
                       input=source, text=True, check=True)

    assemble("sparcv9", "patch", PATCHES)
    sources = {**SOURCES, **large_sources()}
    for arch, (triple, emulator, loader) in TARGETS.items():
        for suffix in ("main", "lib"):
            name = arch + suffix
            assemble(triple, name, sources[name])
        lib = arch + "lib.so"
        exe = arch + "main"
        subprocess.run([*ld, "-shared", "-soname", lib, "-o", lib, arch + "lib.o"],
                       cwd=root, check=True)
        subprocess.run([*ld, "--dynamic-linker", "/usr/" + loader, "-o", exe,
                        exe + ".o", lib], cwd=root, check=True)
        subprocess.run([*ld, "-shared", "-soname", arch + ".so", "-o", arch + ".so",
                        exe + ".o", lib], cwd=root, check=True)
        if runtime_root:
            if not (runtime_root / "usr" / loader).exists():
                raise SystemExit(f"missing guest loader {loader}")
            for binding in [["-U", "LD_BIND_NOW"], ["-E", "LD_BIND_NOW=1"]]:
                cmd = [qemu_dir.resolve() / ("qemu-" + emulator), "-L", runtime_root.resolve(),
                       "-E", "LD_LIBRARY_PATH=.", *binding, "./" + exe]
                result = subprocess.run(cmd, cwd=root, timeout=20, check=False)
                if result.returncode != 71:
                    raise SystemExit(f"{cmd} expected 71, got {result.returncode}")

    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynSpecialReplay.lean", root], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--qemu-dir", type=Path)
    parser.add_argument("--runtime-root", type=Path)
    args = parser.parse_args()
    if bool(args.qemu_dir) != bool(args.runtime_root):
        parser.error("supply both --qemu-dir and --runtime-root")
    with tempfile.TemporaryDirectory() as directory:
        run(args.linker, Path(directory), args.qemu_dir, args.runtime_root)
