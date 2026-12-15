"""Compare Bald data DSO graphs under QEMU/Linux glibc and Lean."""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from dyn_portable import build_probe, fixtures


# Bald target, QEMU binary, Debian cross sysroot and compiler target.
TARGETS = {
    "X86_64": (None, "x86_64-linux-gnu"),
    "X86": ("i386", "i686-linux-gnu"),
    "Arm": ("arm", "arm-linux-gnueabihf"),
    "Aarch64": ("aarch64", "aarch64-linux-gnu"),
    "Riscv64": ("riscv64", "riscv64-linux-gnu"),
    "LoongArch64": ("loongarch64", "loongarch64-linux-gnu"),
    "Ppc64": ("ppc64le", "powerpc64le-linux-gnu"),
    "Ppc64V1": ("ppc64", "powerpc64-linux-gnu"),
    "Ppc32": ("ppc", "powerpc-linux-gnu"),
    "Sparc64": ("sparc64", "sparc64-linux-gnu"),
    "S390x": ("s390x", "s390x-linux-gnu"),
    "M68k": ("m68k", "m68k-linux-gnu"),
    "Sh4": ("sh4", "sh4-linux-gnu"),
}

DRIVER = r"""
typedef unsigned long W;
extern W *dlopen(const char *, int);
extern int dlinfo(void *, int, void *);
extern W *dlsym(W *, const char *);
extern W *dlvsym(W *, const char *, const char *);
extern long write(int, const void *, W);
extern void _exit(int) __attribute__((noreturn));
extern char *dlerror(void);

static W *open_dso(const char *name) {
    W *handle = dlopen(name, 2);
    if (!handle) {
        char *e = dlerror();
        int n = 0;
        while (e[n]) n++;
        write(2, e, n);
        _exit(1);
    }
    return handle;
}

static W bias(W *handle) {
    struct link_map { W l_addr; } *map;
    enum { RTLD_DI_LINKMAP = 2 };
    if (dlinfo(handle, RTLD_DI_LINKMAP, &map)) _exit(3);
    return map->l_addr;
}

__attribute__((noreturn)) void _start(void) {
    W *root = open_dso("./root.so");
    W *a = open_dso("a.so"), *b = open_dso("b.so"), *leaf = open_dso("leaf.so");
    W *slots = dlsym(root, "slots"), *l = dlsym(leaf, "leaf");
    W *av1 = dlvsym(a, "item", "V1"), *av2 = dlsym(a, "item");
    W *bv1 = dlvsym(b, "item", "V1"), *bv2 = dlsym(b, "item");
    if (!slots || !av1 || !bv1 || !av2 || !bv2 || !l) _exit(2);
    W out[] = { bias(root), bias(a), bias(b), bias(leaf),
                (W)slots, slots[0], slots[1], slots[2],
                (W)av1, av1[0], (W)av2, av2[0], av2[1],
                (W)bv1, bv1[0], (W)bv2, bv2[0], bv2[1], (W)l, *l };
    _exit(write(1, out, sizeof(out)) != sizeof(out));
}
"""


def run_driver(work, target, clang, sysroots):
    name, _, width, be, *_ = target.split()
    qemu, triple = TARGETS[name]
    if qemu is None:
        root = Path("/")
        interp = root / "lib64/ld-linux-x86-64.so.2"
        libc = root / "lib" / triple / "libc.so.6"
    else:
        root = sysroots / triple
        interp, = [p for p in root.glob("lib*/ld*.so.*") if not p.is_symlink()]
        libc = root / "lib/libc.so.6"
    env = dict(os.environ)
    library_path = [str(sysroots / "lib/x86_64-linux-gnu")]
    if env.get("LD_LIBRARY_PATH"):
        library_path.append(env["LD_LIBRARY_PATH"])
    env["LD_LIBRARY_PATH"] = os.pathsep.join(library_path)
    cc = [clang, "--target=" + triple]
    if name == "Sh4":
        cc = [sysroots / "bin/sh4-linux-gnu-gcc-14"]
    elif name in ("X86", "X86_64"):
        cc.append("-mstackrealign")
    elif name == "Arm":
        cc.append("-march=armv7-a")
    ld = sysroots / "bin" / (triple + "-ld")
    if not ld.exists():
        ld = clang.with_name("ld.lld")
    subprocess.run([*cc, "-ffreestanding", "-fno-stack-protector", "-fPIC", "-O2",
                    "-c", "-x", "c", "-", "-o", "driver.o"], input=DRIVER,
                   env=env, text=True, check=True, cwd=work)
    subprocess.run([ld, "--allow-shlib-undefined", "-pie", "-e", "_start", "-z", "now", "-o", "driver", "driver.o",
                    "--dynamic-linker=/" + str(interp.relative_to(root)), libc],
                   env=env, check=True, cwd=work)
    for order in ["ab", "ba"]:
        link = work / "root.so"
        link.unlink(missing_ok=True)
        link.symlink_to(order + ".so")
        if qemu is None:
            cmd = [interp, "--library-path", ".", "./driver"]
        else:
            cmd = [sysroots / "bin" / ("qemu-" + qemu), "-L", root,
                   "-E", "LD_LIBRARY_PATH=.:/lib", "./driver"]
        live = subprocess.check_output(cmd, env={}, cwd=work, timeout=15)
        words = struct.unpack((">" if int(be) else "<") + ("20Q" if width == "8" else "20I"), live)
        (work / (order + ".live")).write_text(" ".join(map(str, words)))


def run(root, linker, clang, sysroots):
    probe = root / "abi"
    build_probe(Path(__file__).with_name("dyn_abi_probe.rs"), probe,
                {"bald_elf_arch_dynamic", "bald_elf_types"})
    records = [r for r in subprocess.check_output([probe], text=True).splitlines()
               if r.split()[0] in TARGETS]
    if len(records) != len(TARGETS):
        raise RuntimeError("incomplete target matrix")
    (root / "records").write_text("\n".join(records))
    # Include the standard .ARM.attributes and an empty RISC-V .text so
    # the linker can derive the same float ABI as the glibc sysroots.
    abi_objects = {}
    for name in ("Arm", "Riscv64"):
        obj = root / (name + ".o")
        subprocess.run([clang, "--target=" + TARGETS[name][1], "-x", "c", "-c", "-", "-o", obj],
                       input=b"", check=True)
        abi_objects[name] = [obj]
    for style in ["sysv", "gnu", "both"]:
        fixtures(linker, root, records, style, abi_objects)
        for record in records:
            run_driver(root / record.split()[0], record, clang, sysroots)
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynPortableLive.lean", root, style], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--sysroots", required=True, type=Path)
    parser.add_argument("--clang", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        run(Path(directory), args.linker, args.clang.absolute(), args.sysroots.absolute())
