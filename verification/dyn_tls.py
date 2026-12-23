"""Observe static x86-64 TLS through GD, IE and TLSDESC on glibc."""

import argparse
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
from lean_replay import lean_command
from link_reference_tools import compare_file

MODULES = [("init", "zero", 101, 41), ("other", "more", 202, 53)]
THREADS = 4

PROVIDER = """
.section .tdata,"awT",@progbits
.balign 16
.quad {marker}
.globl baldtls_{first}
.type baldtls_{first},@tls_object
baldtls_{first}:
.quad {value}
.size baldtls_{first},8
.section .tbss,"awT",@nobits
.balign 16
.globl baldtls_{second}
.type baldtls_{second},@tls_object
baldtls_{second}:
.zero 8
.size baldtls_{second},8
"""

ACCESS = """
.globl gd_{name}
gd_{name}:
sub $8,%rsp
data16 leaq baldtls_{name}@tlsgd(%rip), %rdi
.value 0x6666
rex64
call __tls_get_addr@PLT
add $8,%rsp
ret
.globl ie_{name}
ie_{name}:
mov %fs:0,%rax
add baldtls_{name}@gottpoff(%rip),%rax
ret
.globl desc_{name}
desc_{name}:
sub $8,%rsp
leaq baldtls_{name}@tlsdesc(%rip),%rax
call *baldtls_{name}@tlscall(%rax)
add %fs:0,%rax
add $8,%rsp
ret
"""

# The replay expects the slots for TLS before those for functions.
SCRIPT = """
SECTIONS {
  . = SIZEOF_HEADERS;
  .hash : { *(.hash) }
  .gnu.hash : { *(.gnu.hash) }
  .dynsym : { *(.dynsym) }
  .dynstr : { *(.dynstr) }
  .rela.dyn : { *(.rela.dyn) }
  .rela.plt : { *(.rela.plt) }
  . = ALIGN(0x1000);
  .plt : { *(.plt) *(.plt.sec) }
  .text : { *(.text) }
  . = ALIGN(0x1000);
  .dynamic : { *(.dynamic) }
  .got : { *(.got) }
  .got.plt : { *(.got.plt) }
}
"""


def names(i):
    return MODULES[i][:2]


def provider(i):
    return f"bald_tls_{i}.so"


def arguments(work, name, deps):
    return ["-z", "now", "--hash-style=both", "-shared", "-soname", name, work / (name + ".o"), *deps]


def build(linker, work, reference=False):
    def link(source, name, deps=()):
        subprocess.run(["as", "--64", "-o", work / (name + ".o")], input=source, check=True, text=True)
        args = arguments(work, name, deps)
        subprocess.run([linker, "-o", work / name, *args], check=True)
        if reference:
            compare_file(linker, work / name, *args)

    root = ".text\n.globl tls_tp\ntls_tp:\nmov %fs:0,%rax\nret\n"
    deps = []
    for i, (first, second, marker, value) in enumerate(MODULES):
        link(PROVIDER.format(first=first, second=second, marker=marker, value=value), provider(i))
        deps.append(work / provider(i))
        root += ACCESS.format(name=first) + ACCESS.format(name=second)
    if reference:
        (work / "slots.ld").write_text(SCRIPT)
        deps += ["-T", work / "slots.ld"]
    link(root, "root.so", deps)
    return arguments(work, "root.so", deps)


def observe(work, reference):
    path = work / "root.so"
    root = ct.CDLL(str(path), mode=os.RTLD_NOW)
    libs = [ct.CDLL(str(work / provider(i)), mode=os.RTLD_NOLOAD | os.RTLD_NOW)
            for i in range(len(MODULES))]
    info = ct.CDLL(None).dlinfo
    info.argtypes = [ct.c_void_p, ct.c_int, ct.POINTER(ct.c_size_t)]

    def query(lib, kind):
        value = ct.c_size_t()
        if info(lib._handle, kind, ct.byref(value)) or not value.value:
            raise RuntimeError(f"dlinfo failed: {kind}")
        return value.value

    # RTLD_DI_LINKMAP points to l_addr. RTLD_DI_TLS_MODID returns the ID.
    bias = ct.c_uint64.from_address(query(root, 2)).value
    if reference:
        plt = sections(path)[".got.plt"][0] + 24
        helper = ct.c_uint64.from_address(bias + plt).value
        if not helper or helper != ct.cast(ct.CDLL(None).__tls_get_addr, ct.c_void_p).value:
            raise RuntimeError("unexpected glibc resolver address")
    ids = [query(lib, 9) for lib in libs]
    calls = {name: getattr(root, name) for name in ["tls_tp"] + [
        f"{kind}_{n}" for kind in ("gd", "ie", "desc") for i in range(len(libs)) for n in names(i)]}
    for f in calls.values():
        f.restype = ct.c_void_p
        f.argtypes = []
    barrier = Barrier(THREADS, timeout=15)

    def worker(t):
        tp = calls["tls_tp"]()
        windows = []
        for i, lib in enumerate(libs):
            addresses = [[calls[f"{kind}_{name}"]() for kind in ("gd", "ie", "desc")]
                         for name in names(i)]
            # Force a GD access before asking glibc for RTLD_DI_TLS_DATA.
            base = query(lib, 10)
            if addresses != [[base + 8] * 3, [base + 16] * 3]:
                raise RuntimeError(f"inconsistent access models: {addresses}")
            initial = ct.string_at(base, 24)
            if struct.unpack("<3Q", initial) != (*MODULES[i][2:], 0):
                raise RuntimeError("wrong TLS template")
            windows.append((tp, base, initial, addresses))
        barrier.wait()
        for i, (_, _, _, addresses) in enumerate(windows):
            ct.c_uint64.from_address(addresses[0][0]).value = 100 * ids[i] + t
            ct.c_uint64.from_address(addresses[1][2]).value = 1000 * ids[i] + t
        barrier.wait()
        return [(tp, base, initial, addresses, ct.string_at(base, 24))
                for tp, base, initial, addresses in windows]

    with ThreadPoolExecutor(max_workers=THREADS) as executor:
        rows = list(executor.map(worker, range(THREADS)))
    got = sections(path)[".got"][0]
    for i, ident in enumerate(ids):
        tp, base = rows[0][i][:2]
        print(ident, tp - base)
        for j in range(2):
            slot = got + 40 * (i * 2 + j)
            print(slot, *struct.unpack("<5Q", ct.string_at(bias + slot, 40)))
    for thread in rows:
        for tp, base, initial, addresses, final in thread:
            print(tp, base, *initial, *addresses[0], *addresses[1], *final)


def mutations(work, reference, args):
    root = work / "root.so"
    raw = root.read_bytes()
    rela = sections(root)[".rela.dyn"][1]
    for name, offset in [("module", 8), ("symbol", 24 + 12), ("offset", 48 + 16),
                         ("desc", 72 + 8), ("site", 72)]:
        buf = bytearray(raw)
        buf[rela + offset] ^= 1
        (work / name).write_bytes(buf)
        if reference:
            compare_file(reference, work / name, *args, failure="link-reference: ")
    buf = bytearray((work / provider(0)).read_bytes())
    start, = struct.unpack_from("<Q", buf, 32)
    count, = struct.unpack_from("<H", buf, 56)
    tls, = [i for i in range(start, start + count * 56, 56) if struct.unpack_from("<I", buf, i)[0] == 7]
    struct.pack_into("<Q", buf, tls + 32, 25)
    (work / "bad-size").write_bytes(buf)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--reference", type=Path, help="build and audit the DSOs with LinkReferenceLinker")
    mode.add_argument("--observe", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--versioned", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.observe:
        observe(args.observe, args.versioned)
        return
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        command = build(args.reference or args.linker, work, args.reference is not None)
        with (work / "trace").open("w") as out:
            info = ["--versioned"] if args.reference else []
            subprocess.run([sys.executable, __file__, "--observe", tmp, *info], check=True, stdout=out,
                           env={**os.environ, "LD_LIBRARY_PATH": tmp})
        mutations(work, args.reference, command)
        replay = [*lean_command("DynTlsReplay"), tmp]
        subprocess.run(replay, check=True)
        if args.reference:
            trace = work / "trace"
            lines = trace.read_text().splitlines()
            for row, field, reason in [(1, 2, "loaded TLS words"), (5, 5, "loaded TLS words"),
                                       (6, 26, "thread address"), (8, 34, "thread bytes")]:
                values = lines[row].split()
                values[field] = str(int(values[field]) ^ 1)
                bad = lines.copy()
                bad[row] = " ".join(values)
                trace.write_text("\n".join(bad) + "\n")
                p = subprocess.run(replay, capture_output=True, text=True, timeout=60)
                if p.returncode <= 0 or reason not in p.stderr:
                    raise RuntimeError(f"expected {reason!r} after changing {(row, field)}: {p}")


if __name__ == "__main__":
    main()
