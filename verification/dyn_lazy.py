"""Observe real x86-64 GOT words before, during and after lazy PLT binding."""

import argparse
import ctypes as ct
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from dyn_native import LinkMap, sections


ROOT = """
.text
.globl bald_lazy_one, bald_lazy_two
bald_lazy_one: jmp bald_lazy_first@PLT
bald_lazy_two: jmp bald_lazy_second@PLT
.data
.globl bald_lazy_ptr
bald_lazy_ptr: .quad bald_lazy_data
"""

PROVIDER = """
.data
.globl bald_lazy_data
bald_lazy_data: .quad 77
.text
.globl bald_lazy_first, bald_lazy_second
bald_lazy_first:
mov $11,%eax
ret
bald_lazy_second:
mov $42,%eax
ret
"""

CASES = ["lazy", "reverse", "now", "flags", "flags1", "tag", "runtime",
         "relro", "relro-now", "relro-runtime",
         "missing", "missing-runtime", "missing-flags", "missing-tag", "version-skew"]


def build(linker, directory, case):
    directory.mkdir()
    script = directory / "version.map"
    script.write_text("BALD_1 { global: bald_lazy_*; };")

    def emit(role, asm, extra):
        obj = directory / f"{role}.o"
        name = f"bald_lazy_{role}.so"
        subprocess.run(["as", "--64", "-o", obj], input=asm, text=True, check=True)
        subprocess.run([linker, "-shared", "-soname", name, "--hash-style=both",
                        "-o", directory / name, obj, *extra], check=True)
        return directory / name

    version = [f"--version-script={script}"]
    provider = emit("lib", PROVIDER, version)
    flag = case.split("-")[-1]
    mode = "now" if flag in {"flags", "flags1", "tag", "now"} else "lazy"
    protection = ["-z", "relro"] if case.startswith("relro") else []
    root = emit("root", ROOT, ["-z", mode, *protection, "--no-as-needed", provider])
    if case == "relro":
        # Feed modified headers solely to the checker. Moving the start
        # into a slot's page still protects that whole page if it ends
        # on the next boundary. One byte less leaves the page writable.
        raw = bytearray(root.read_bytes())
        phoff, = struct.unpack_from("<Q", raw, 32)
        count, = struct.unpack_from("<H", raw, 56)
        hdr, = [p for p in range(phoff, phoff+56*count, 56) if
                struct.unpack_from("<I", raw, p)[0] == 0x6474e552]
        first = sections(root)[".got.plt"][0]+24
        start = first+16
        end = (start//4096+1)*4096
        for name, size in [("overlap", end-start), ("partial", end-start-1)]:
            struct.pack_into("<QQQQQ", raw, hdr+8, start, start, start, 0, size)
            (directory / name).write_bytes(raw)
    if case == "version-skew":
        # Keep all definitions, but remove a mandatory version. A lazy
        # PLT does not defer the dependency contract itself.
        script.write_text("BALD_2 { global: bald_lazy_*; };")
        emit("lib", PROVIDER, version)
    elif case.startswith("missing"):
        # Retain the required version but remove one of its functions.
        emit("lib", PROVIDER.replace("bald_lazy_second", "bald_lazy_gone"), version)
    if flag in {"flags", "flags1", "tag"}:
        # Test each of the three immediate-binding signals in isolation.
        raw = bytearray(root.read_bytes())
        start = sections(root)[".dynamic"][1]
        flags = raw.index(struct.pack("<QQ", 30, 8), start)
        flags1 = raw.index(struct.pack("<QQ", 0x6ffffffb, 1), start)
        if flag == "tag":
            struct.pack_into("<QQ", raw, flags, 24, 0)
        elif flag == "flags1":
            struct.pack_into("<Q", raw, flags + 8, 0)
        if flag != "flags1":
            struct.pack_into("<Q", raw, flags1 + 8, 0)
        root.write_bytes(raw)


def writable(address):
    for row in Path("/proc/self/maps").read_text().splitlines():
        span, perm, *_ = row.split()
        low, high = [int(x, 16) for x in span.split("-")]
        if low <= address < high:
            return "w" in perm
    raise RuntimeError(f"unmapped address {address:#x}")


def observe(directory, case):
    # ctypes.CDLL adds RTLD_NOW. Call dlopen directly for true lazy mode.
    dl = ct.CDLL(None)
    dl.dlopen.argtypes = [ct.c_char_p, ct.c_int]
    dl.dlopen.restype = ct.c_void_p
    dl.dlerror.restype = ct.c_char_p
    dl.dlsym.argtypes = [ct.c_void_p, ct.c_char_p]
    dl.dlsym.restype = ct.c_void_p
    dl.dlinfo.argtypes = [ct.c_void_p, ct.c_int, ct.POINTER(ct.POINTER(LinkMap))]
    root = directory / "bald_lazy_root.so"
    handle = dl.dlopen(os.fsencode(root), os.RTLD_NOW if case.endswith("runtime") else os.RTLD_LAZY)
    if not handle:
        error = dl.dlerror()
        if case == "version-skew" and b"BALD_1" in error:
            print("version")
            return
        if not case.startswith("missing-") or b"bald_lazy_second" not in error:
            raise RuntimeError(error)
        print("reject")
        return
    if case.startswith("missing-") or case == "version-skew":
        raise RuntimeError("eager loader ignored missing symbol")
    link = ct.POINTER(LinkMap)()
    if dl.dlinfo(handle, 2, ct.byref(link)) != 0:
        raise RuntimeError("dlinfo failed")
    main = link.contents.bias
    dependency = link.contents.next.contents.bias
    got = main + sections(root)[".got.plt"][0] + 24
    if case.startswith("relro"):
        if writable(main + sections(root)[".dynamic"][0]) or writable(got) != (case != "relro-now"):
            raise RuntimeError("wrong permissions after RELRO")
    ptr = dl.dlsym(handle, b"bald_lazy_ptr")
    if ct.c_uint64.from_address(ptr).value != dl.dlsym(handle, b"bald_lazy_data"):
        raise RuntimeError("non-PLT relocation should be immediate")
    calls = [ct.CFUNCTYPE(ct.c_int)(dl.dlsym(handle, n))
             for n in (b"bald_lazy_one", b"bald_lazy_two")]
    print(main, dependency, ct.c_uint64.from_address(ptr).value, flush=True)

    def report(index):
        print(index, ct.c_uint64.from_address(got).value,
              ct.c_uint64.from_address(got+8).value, flush=True)

    report(0)
    for i in ([1, 1, 0, 1] if case == "reverse" else [0, 0, 1, 0]):
        if calls[i]() != [11, 42][i]:
            raise RuntimeError("wrong PLT target")
        report(i+1)


def run(linker, tmp):
    manifests = []
    for case in CASES:
        directory = tmp / case
        build(linker, directory, case)
        env = dict(os.environ, LD_LIBRARY_PATH=str(directory))
        for key in ("LD_BIND_NOW", "LD_BIND_NOT", "LD_DYNAMIC_WEAK"):
            env.pop(key, None)
        result = subprocess.run([sys.executable, __file__, "--observe", directory, case],
                                env=env, capture_output=True, text=True)
        if case == "missing":
            if result.returncode != 127 or "bald_lazy_second" not in result.stderr:
                raise RuntimeError(f"expected fatal first use: {result.stderr}")
            result.stdout += "2 missing\n"
        elif result.returncode:
            raise RuntimeError(f"{case}: {result.stderr}")
        manifest = directory / "observed"
        manifest.write_text(case + "\n" + result.stdout)
        manifests.append(manifest)
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynLazyReplay.lean", *manifests], check=True)
    print(f"Compared {len(manifests)} PLT binding histories with glibc")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--observe", nargs=2, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.observe:
        observe(Path(args.observe[0]), args.observe[1])
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args.linker, Path(tmp))
