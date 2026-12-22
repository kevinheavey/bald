"""Exercise ELF64 dynamic hash order, independent counts and extended e_shnum."""

import argparse
import ctypes
from itertools import product
from pathlib import Path
import struct
import subprocess
import tempfile

from lean_replay import lean_command


def extended(data, shoff, count):
    # Put SHT_DYNSYM beyond the 16-bit range and update its section links.
    extra = bytearray(data)
    new_index = 65536
    headers = bytearray((new_index + 1) * 64)
    headers[:count * 64] = data[shoff:shoff + count * 64]
    old = next(i for i in range(count) if struct.unpack_from("<I", headers, i * 64 + 4)[0] == 11)
    headers[new_index * 64:] = headers[old * 64:old * 64 + 64]
    headers[old * 64:old * 64 + 64] = bytes(64)
    for i in range(count):
        if struct.unpack_from("<I", headers, i * 64 + 40)[0] == old:
            struct.pack_into("<I", headers, i * 64 + 40, new_index)
    struct.pack_into("<Q", headers, 32, new_index + 1)
    extra.extend(bytes(-len(data) % 8))
    struct.pack_into("<Q", extra, 40, len(extra))
    struct.pack_into("<H", extra, 60, 0)
    return extra + headers


def sectionless(data):
    shoff, = struct.unpack_from("<Q", data, 40)
    image = bytearray(data[:shoff])
    image[40:48] = bytes(8)
    image[58:64] = bytes(6)
    return image


def build(linker, root):
    root.mkdir()
    # The hash recurrence h*33+c gives "ax" and "bW" equal contributions.
    names = ["hash_" + "".join(seq) for seq in product(["ax", "bW"], repeat=5)]
    source = ".data\n" + "".join(f".globl {name}\n{name}: .quad {i}\n"
                                 for i, name in enumerate(names))
    obj = root / "hash.o"
    subprocess.run(["as", "--64", "-o", obj], input=source, text=True, check=True)

    def link(style, name):
        subprocess.run([linker, "-shared", "-z", "now", "-z", "noexecstack", "-soname", name,
                        f"--hash-style={style}", "-o", root / name, obj], check=True)

    for style in ("gnu", "sysv", "both"):
        link(style, style + ".so")
        data = (root / (style + ".so")).read_bytes()
        (root / ("stripped-" + style + ".so")).write_bytes(sectionless(data))
    imports = ".text\ncall hash_a@PLT\ncall hash_b@PLT\ncall hash_c@PLT\n"
    subprocess.run(["as", "--64", "-o", obj], input=imports, text=True, check=True)
    link("gnu", "imports.so")
    (root / "stripped-imports.so").write_bytes(sectionless((root / "imports.so").read_bytes()))

    data = (root / "gnu.so").read_bytes()
    shoff, = struct.unpack_from("<Q", data, 40)
    count, = struct.unpack_from("<H", data, 60)
    (root / "extended.so").write_bytes(extended(data, shoff, count))
    for style in ("gnu", "sysv", "both", "extended", "stripped-gnu", "stripped-sysv", "stripped-both"):
        lib = ctypes.CDLL(str(root / (style + ".so")))
        for i, name in enumerate(names):
            if ctypes.c_uint64.in_dll(lib, name).value != i:
                raise RuntimeError(f"wrong native address for {name}")

    hash_row = next(pos for pos in range(shoff, shoff + 64 * count, 64)
                    if struct.unpack_from("<I", data, pos + 4)[0] == 0x6FFFFFF6)
    off, size = struct.unpack_from("<QQ", data, hash_row + 24)
    # Stop at the penultimate link. The file and symbol table sizes are unchanged.
    bad = bytearray(data)
    if bad[off + size - 8] & 1 or not bad[off + size - 4] & 1:
        raise RuntimeError("expected a single collision chain")
    bad[off + size - 8] |= 1
    (root / "truncated.so").write_bytes(bad)
    (root / "stripped-truncated.so").write_bytes(sectionless(bad))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        bald, bfd = Path(tmp) / "bald", Path(tmp) / "bfd"
        build(args.linker, bald)
        build("ld.bfd", bfd)
        subprocess.run([*lean_command("DynHashReplay"), bald, bfd], check=True)
    print("Bald and GNU ld: 18 hash checks passed, 4 truncated chains rejected")
