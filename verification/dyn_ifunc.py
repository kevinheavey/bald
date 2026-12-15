"""Cross-check actual Bald/glibc eager indirect function relocations."""

import argparse
import ctypes as ct
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile


CLIENT = """
.text
.globl external_call, local_call
external_call: jmp dyn_choose@PLT
.globl via_got
via_got: jmp *prev@GOTPCREL(%rip)
local_call: jmp internal@PLT
.type internal,@gnu_indirect_function
internal: lea localtarget(%rip), %rax
ret
localtarget: mov $99,%eax
ret
.data
.globl ptr
ptr: .quad dyn_choose+7
.quad prev
.symver prev,dyn_choose@OLD
.quad internal
.section .note.GNU-stack,"",@progbits
"""

INDIRECT = """
.text
.globl modern
.type modern,@gnu_indirect_function
modern: lea target(%rip),%rax
ret
target: mov $42,%eax
ret
.globl old
.type old,@gnu_indirect_function
old: lea target2(%rip),%rax
ret
target2: mov $7,%eax
ret
.symver modern,dyn_choose@@NEW,remove
.symver old,dyn_choose@OLD,remove
.section .note.GNU-stack,"",@progbits
"""

ORDINARY = """
.text
.globl modern, old
.type modern,@function
modern: mov $52,%eax
ret
.type old,@function
old: mov $17,%eax
ret
.symver modern,dyn_choose@@NEW,remove
.symver old,dyn_choose@OLD,remove
.section .note.GNU-stack,"",@progbits
"""

VERSIONS = """
OLD { global: dyn_choose; };
NEW { global: dyn_choose; } OLD;
"""


def bias(handle):
    # RTLD_DI_LINKMAP supplies l_addr as the first word.
    info = ct.CDLL(None).dlinfo
    info.argtypes = [ct.c_void_p, ct.c_int, ct.POINTER(ct.c_void_p)]
    link_map = ct.c_void_p()
    if info(handle._handle, 2, ct.byref(link_map)) != 0:
        raise RuntimeError("dlinfo failed")
    return ct.c_uint64.from_address(link_map.value).value


def sections(path):
    text = subprocess.check_output(["readelf", "-SW", path], text=True)
    return {n: (int(a, 16), int(o, 16), int(size, 16)) for n, a, o, size in re.findall(
        r"\]\s+(\.\S+)\s+\S+\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)", text)}


def observe(client, library, indirect):
    provider = ct.CDLL(str(library), mode=os.RTLD_NOW)
    module = ct.CDLL(str(client), mode=os.RTLD_NOW)
    actual = (module.external_call(), module.via_got(), module.local_call())
    expected = (42, 7, 99) if indirect else (52, 17, 99)
    if actual != expected:
        raise RuntimeError(f"IFUNC PLT, GOT or local call disagreed: {actual}")
    base = bias(module)
    data = sections(client)
    ptr = ct.addressof(ct.c_uint64.in_dll(module, "ptr")) - base
    got, jump, igot = data[".got"][0], data[".got.plt"][0] + 24, data[".igot"][0]
    words = [ct.c_uint64.from_address(base + offset).value
             for offset in (ptr, ptr+8, ptr+16, got, jump, igot)]
    print(base, bias(provider), indirect, ptr, got, jump, igot, *words)


def mutations(client):
    raw = client.read_bytes()
    data = sections(client)
    _, start, size = data[".rela.dyn"]
    local, = [i for i in range(start, start+size, 24) if struct.unpack_from("<Q", raw, i+8)[0] == 37]
    count = raw.index(struct.pack("<QQ", 0x6FFFFFF9, 1), data[".dynamic"][1])
    for label, pos, value in [
        ("target", local+16, 0),
        ("symbol", local+8, 37 + 2**32),
        ("overlap", local, data[".data"][0]+1),
        ("count", count+8, size//24),
        ("version", raw.index(b"OLD\0", data[".dynstr"][1]), 0),
    ]:
        damaged = bytearray(raw)
        struct.pack_into("<B" if label == "version" else "<Q", damaged, pos, value)
        client.with_suffix(".so." + label).write_bytes(damaged)


def run(linker, directory):
    script = directory / "versions.map"
    script.write_text(VERSIONS)

    def link(name, source, soname, *extra):
        obj = directory / f"{name}.o"
        path = directory / f"{name}.so"
        subprocess.run(["as", "--64", "-o", obj], input=source, text=True, check=True)
        subprocess.run([linker, "-shared", "-z", "now", "--hash-style=both", "-soname",
                        soname, "-o", path, obj, *extra], check=True)
        return path

    provider = link("indirect", INDIRECT, "libdynchoose.so", f"--version-script={script}")
    ordinary = link("ordinary", ORDINARY, "libdynchoose.so", f"--version-script={script}")
    client = link("client", CLIENT, "client.so", provider)
    mutations(client)
    # Load the same client bytes in fresh processes with two ABI-compatible
    # versions of the provider. Only one version exports IFUNC definitions.
    for library in [provider, ordinary]:
        args = subprocess.check_output(
            [sys.executable, __file__, "--observe", client, library, str(int(library == provider))],
            text=True).split()
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynIfuncReplay.lean", client, library, *args], check=True)
    print("Verified IFUNC and IRELATIVE with two versions, ordinary replacement and 6 words")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--observe", nargs=3)
    args = parser.parse_args()
    if args.observe:
        observe(Path(args.observe[0]), Path(args.observe[1]), int(args.observe[2]))
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args.linker, Path(tmp))
