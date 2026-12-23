"""Observe GD and dynamic TLSDESC on long-lived threads across dlclose/dlopen."""

import argparse
import _ctypes
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from threading import Barrier

from dyn_native import sections
from dyn_tls import ACCESS, PROVIDER, THREADS
from lean_replay import lean_command
from link_reference_tools import compare_file

ROUNDS = 3
PAD = 8192


def arguments(work, name, deps):
    return ["-z", "now", "--hash-style=both", "-shared", "-soname", name, work / (name + ".o"), *deps]


def build(linker, work, reference=False):
    def link(source, name, deps=()):
        subprocess.run(["as", "--64", "-o", work / (name + ".o")], input=source, check=True, text=True)
        args = arguments(work, name, deps)
        subprocess.run([linker, "-o", work / name, *args], check=True)
        if reference:
            compare_file(linker, work / name, *args)

    # Avoid DF_STATIC_TLS. Exhaust glibc's optional static TLS surplus so that
    # the loader has to install a dynamic descriptor, even under BIND_NOW.
    access = ACCESS.split(".globl ie_")[0] + ".globl desc_" + ACCESS.split(".globl desc_")[1]
    root = ".text\n.globl tls_tp\ntls_tp:\nmov %fs:0,%rax\nret\n"
    root += "".join(f".type {name},@function\n" for name in
                    ("tls_tp", "gd_init", "gd_zero", "desc_init", "desc_zero"))
    for i in range(ROUNDS):
        lib = f"dtv{i}.so"
        source = PROVIDER.format(first="init", second="zero", marker=101+i, value=53+i)
        link(source + f".zero {PAD}\n", lib)
        link(root + access.format(name="init") + access.format(name="zero"), f"root{i}.so",
             [work / lib])


def observe(work):
    info = ct.CDLL(None).dlinfo
    info.argtypes = [ct.c_void_p, ct.c_int, ct.POINTER(ct.c_size_t)]

    def query(lib, kind):
        value = ct.c_size_t()
        if info(lib._handle, kind, ct.byref(value)):
            raise RuntimeError(f"dlinfo failed: {kind}")
        return value.value

    barrier = Barrier(THREADS, timeout=15)
    with ThreadPoolExecutor(max_workers=THREADS) as pool:
        list(pool.map(lambda _: barrier.wait(), range(THREADS)))
        for i in range(ROUNDS):
            path, dep = work / f"root{i}.so", work / f"dtv{i}.so"
            root = ct.CDLL(str(path), mode=os.RTLD_NOW)
            lib = ct.CDLL(str(dep), mode=os.RTLD_NOLOAD | os.RTLD_NOW)
            bias = ct.c_uint64.from_address(query(root, 2)).value
            ident = query(lib, 9)
            print(ident, bias)
            got = sections(path)[".got"][0]
            for site in (got, got+32):
                words = struct.unpack("<4Q", ct.string_at(bias+site, 32))
                arg = words[-1]
                if not 4096 < arg < 2**63:
                    raise RuntimeError(f"expected a dynamic descriptor: {words}")
                print(site, *words, *struct.unpack("<3Q", ct.string_at(arg, 24)))

            calls = {name: getattr(root, name) for name in ["tls_tp", "gd_init", "gd_zero",
                                                            "desc_init", "desc_zero"]}
            for f in calls.values():
                f.restype = ct.c_void_p
                f.argtypes = []

            def worker(t):
                tp = calls["tls_tp"]()
                before = query(lib, 10)
                kinds = ["desc", "gd"] if t % 2 == 0 else ["gd", "desc"]

                def addresses():
                    return [calls[f"{k}_{n}"]() for k in kinds for n in ("init", "zero")]

                first = addresses()
                base = query(lib, 10)
                if not base or first != [base+8, base+16]*2:
                    raise RuntimeError(f"dynamic TLS address mismatch: {base}, {first}")
                initial = ct.string_at(base, 24+PAD)
                barrier.wait()
                ct.c_uint64.from_address(first[0]).value = 100*i+t+1
                ct.c_uint64.from_address(first[3]).value = 1000*i+t+20
                barrier.wait()
                again = addresses()
                final = ct.string_at(base, 24+PAD)
                if any(initial[24:]) or any(final[24:]):
                    raise RuntimeError("unexpected .tbss padding")
                return [tp, before, base, *first, *initial[:24], *again, *final[:24]]

            for row in pool.map(worker, range(THREADS)):
                print(*row)
            _ctypes.dlclose(lib._handle)
            _ctypes.dlclose(root._handle)
            for p in [path, dep]:
                try:
                    ct.CDLL(str(p), mode=os.RTLD_NOLOAD | os.RTLD_NOW)
                except OSError:
                    continue
                raise RuntimeError(f"module still resident: {p}")


def reference_controls(reference, root, changes):
    # Redirect each first RIP-relative operand to the other slot for
    # the same TLS symbol. Leave both dynamic relocation groups intact.
    sec = sections(root)
    text, start = sec[".text"]
    got, _ = sec[".got"]
    raw = root.read_bytes()
    for name, opcode, source, dest in [("gd-code", b"\x66\x48\x8d\x3d", 0, 16),
                                       ("desc-code", b"\x48\x8d\x05", 16, 0)]:
        field = raw.index(opcode, start) + len(opcode)
        value, = struct.unpack_from("<i", raw, field)
        pc = text + field - start + 4
        if pc + value != got + source:
            raise RuntimeError("expected first GD and TLSDESC pair")
        changed = bytearray(raw)
        struct.pack_into("<i", changed, field, got + dest - pc)
        (root.parent / name).write_bytes(changed)
        changes.append(name)
    for name in changes:
        compare_file(reference, root.parent / name, *arguments(root.parent, root.name, [root.parent / "dtv0.so"]),
                     failure="link-reference: ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--reference", type=Path, help="build and check both DSOs with LinkReferenceLinker")
    mode.add_argument("--observe", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.observe:
        observe(args.observe)
        return
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        build(args.reference or args.linker, work, args.reference is not None)
        with (work / "trace").open("w") as out:
            subprocess.run([sys.executable, __file__, "--observe", tmp], check=True, stdout=out,
                           env={**os.environ, "LD_LIBRARY_PATH": tmp, "GLIBC_TUNABLES":
                                "glibc.rtld.optional_static_tls=0"})
        root = work / "root0.so"
        rela = sections(root)[".rela.dyn"][1]
        for name, offset in [("module", 8), ("offset", 24 + 16), ("desc", 48 + 8), ("site", 48)]:
            raw = bytearray(root.read_bytes())
            raw[rela + offset] ^= 1
            (work / name).write_bytes(raw)
        if args.reference:
            reference_controls(args.reference, root, ["module", "offset", "desc", "site"])
        subprocess.run([*lean_command("DynDtvReplay"), tmp], check=True)


if __name__ == "__main__":
    main()
