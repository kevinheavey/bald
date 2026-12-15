"""Compare eagerly relocated x86-64 DSOs with Lean in both provider orders."""

import argparse
import ctypes
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile


CONSUMER = """
.data
.balign 8
.globl bald_slots
bald_slots:
.quad local
.quad bald_dyn_data-7
.byte 0
.quad local+3
local:
.quad 0

.text
.globl bald_invoke
bald_invoke:
mov bald_dyn_data@GOTPCREL(%rip), %rax
mov (%rax), %edi
jmp bald_dyn_call@PLT
"""

PROVIDER = """
.data
.globl bald_dyn_data
bald_dyn_data:
.long {value}
.text
.globl bald_dyn_call
bald_dyn_call:
leal {bonus}(%rdi), %eax
ret
"""


def observe(path, first, second):
    # A fresh process gives each order a fresh global search scope.
    libs = [ctypes.CDLL(str(path.parent / f"{i}.so"), mode=os.RTLD_GLOBAL | os.RTLD_NOW)
            for i in (first, second)]
    scope = []
    # RTLD_DI_LINKMAP exposes l_addr as the first machine word.
    dlinfo = ctypes.CDLL(None).dlinfo
    dlinfo.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.POINTER(ctypes.c_void_p)]
    for lib in libs:
        link_map = ctypes.c_void_p()
        if dlinfo(lib._handle, 2, ctypes.byref(link_map)) != 0:
            raise RuntimeError("dlinfo failed")
        scope.extend([ctypes.c_uint64.from_address(link_map.value).value,
                      ctypes.addressof(ctypes.c_int.in_dll(lib, "bald_dyn_data")),
                      ctypes.cast(lib.bald_dyn_call, ctypes.c_void_p).value])
    lib = ctypes.CDLL(str(path), mode=os.RTLD_NOW)
    if lib.bald_invoke() != first * 101:
        raise RuntimeError("unexpected GOT load or PLT call")
    slots, got, jump = locations(path)
    bias = ctypes.addressof(ctypes.c_char.in_dll(lib, "bald_slots")) - slots
    words = [ctypes.c_uint64.from_address(bias + site).value
             for site in (got, jump, slots, slots + 8, slots + 17)]
    print(*scope, bias, *words)


def sections(path):
    headers = subprocess.check_output(["readelf", "-SW", path], text=True)
    return {name: (int(addr, 16), int(off, 16)) for name, addr, off in re.findall(
        r"\]\s+(\.\S+)\s+\S+\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)", headers)}


def locations(path):
    # Use section addresses, never decode the relocation records for the oracle.
    addrs = {name: addr for name, (addr, _) in sections(path).items()}
    return addrs[".data"], addrs[".got"], addrs[".got.plt"] + 24


def mutations(path):
    raw = path.read_bytes()
    offsets = {name: off for name, (_, off) in sections(path).items()}
    count = raw.index(struct.pack("<QQ", 0x6FFFFFF9, 1), offsets[".dynamic"])
    for label, pos in {
        "implicit": offsets[".data"],
        "explicit": offsets[".rela.dyn"] + 16,
        "symbol": raw.index(b"bald_dyn_data", offsets[".dynstr"]),
        "kind": offsets[".rela.plt"] + 8,
        "count": count + 8,
        "index": offsets[".rela.plt"] + 15,
        "packed": offsets[".relr.dyn"],
    }.items():
        bad = bytearray(raw)
        bad[pos] ^= 0x02
        path.with_suffix(".so." + label).write_bytes(bad)


def run(linker, directory):
    def link(name, source):
        obj = directory / f"{name}.o"
        path = directory / f"{name}.so"
        subprocess.run(["as", "--64", "-o", obj], input=source, text=True, check=True)
        subprocess.run([linker, "-shared", "-z", "now", "-z", "pack-relative-relocs",
                        "--hash-style=sysv", "-o", path, obj], check=True)
        return path

    for i in (1, 2):
        provider = link(i, PROVIDER.format(value=i, bonus=100*i))
        bad = bytearray(provider.read_bytes())
        off = sections(provider)[".hash"][1]
        buckets, = struct.unpack_from("<I", bad, off)
        bad[off+8:off+8+4*buckets] = bytes(4*buckets)
        provider.with_suffix(".so.bad").write_bytes(bad)
    path = link("consumer", CONSUMER)
    mutations(path)
    for first in (1, 2):
        observed = subprocess.check_output(
            [sys.executable, __file__, "--observe", path, str(first)], text=True)
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/RelrDynamicReplay.lean", path,
                        directory / f"{first}.so", directory / f"{3-first}.so",
                        *map(str, locations(path)), *observed.split()], check=True)
    print("Verified five dynamic words in both provider orders and rejected corruptions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--observe", nargs=2)
    args = parser.parse_args()
    if args.observe:
        provider = int(args.observe[1])
        observe(Path(args.observe[0]), provider, 3 - provider)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args.linker, Path(tmp))
