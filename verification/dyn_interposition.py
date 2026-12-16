"""Compare x86-64 version and preemption decisions with glibc in fresh processes."""

import argparse
import ctypes as ct
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from dyn_native import link, loaded, sections, soname


SLOT = ".data\n.globl bald_lookup_slot\nbald_lookup_slot: .quad bald_lookup_value\n"
LEFT = ".data\n.globl bald_lookup_value\nbald_lookup_value: .quad 11\n"
RIGHT = LEFT.replace("11", "22")
ANCHOR = ".data\n.globl anchor\nanchor: .quad 1\n"
V1 = "V1 { global: bald_lookup_value; };"
ALIASES = """
.data
.globl a,b
a: .quad 11
b: .quad 12
.symver a,bald_lookup_value@V1,remove
.symver b,bald_lookup_value@@V2,remove
"""


def build(linker, directory, label):
    directory.mkdir()
    style = "sysv" if label.startswith("sysv") else "both"

    def emit(role, asm, version=None):
        needs = ["left", "right"] if role == "root" else []
        link(linker, directory, role, style, asm, needs, version)
        return directory / soname(role)

    if label in {"plain", "symbolic-tag", "symbolic-flag"}:
        path = emit("left", LEFT + SLOT)
        emit("right", ANCHOR)
        emit("root", RIGHT)
    elif label in {"version", "hidden-request", "weak-requirement", "hidden-global"}:
        emit("left", ANCHOR)
        emit("right", RIGHT, V1)
        path = emit("root", SLOT)
        if label == "weak-requirement":
            emit("left", LEFT)
            emit("right", RIGHT, V1.replace("V1", "V2"))
        else:
            left = emit("left", LEFT + ANCHOR, "OTHER { global: anchor; };")
            if label == "hidden-global":
                path = left
    else:
        weak = label in {"weak", "dynamic-weak"}
        path = emit("left", LEFT.replace(".globl", ".weak") if weak else LEFT)
        emit("right", RIGHT)
        emit("root", SLOT)
        if label.startswith(("sysv", "gnu")):
            emit("left", ALIASES, V1 + "\nV2 { global: bald_lookup_value; } V1;")

    raw = bytearray(path.read_bytes())
    offsets = {name: off for name, (_, off) in sections(path).items()}
    if label.startswith("symbolic"):
        # Keep the same relocation. Only the lookup policy changes.
        if label == "symbolic-tag":
            key, value = 0x6FFFFFFB, (16, 0)
        else:
            key, value = 30, (30, 10)
        off = raw.index(struct.pack("<Q", key), offsets[".dynamic"])
        struct.pack_into("<QQ", raw, off, *value)
    elif label == "hidden-request":
        # The bit is in Vernaux.vna_other, independently of .gnu.version.
        raw[offsets[".gnu.version_r"] + 16 + 7] |= 0x80
    elif label == "weak-requirement":
        raw[offsets[".gnu.version_r"] + 16 + 4] |= 2
    elif label == "hidden-global":
        # A hidden alias with the global index cannot serve as a
        # fallback for a named import.
        off = offsets[".gnu.version"]
        for i in (1, 2):
            if struct.unpack_from("<H", raw, off + i*2)[0] == 1:
                struct.pack_into("<H", raw, off + i*2, 0x8001)
    elif label == "common":
        raw[offsets[".dynsym"] + 24 + 4] = 0x15  # STB_GLOBAL, STT_COMMON
    elif label.startswith(("sysv", "gnu")):
        # Make one alias global (index 1), the other legacy (index 2).
        # A SysV chain can visit these rows in either order.
        struct.pack_into("<HH", raw, offsets[".gnu.version"] + 2, 1, 0x8002)
        if label == "sysv-hidden":
            raw[offsets[".dynsym"] + 24 + 5] = 2
        if label == "sysv-ambiguous":
            # Both are deferred, so the next object wins.
            struct.pack_into("<HH", raw, offsets[".gnu.version"] + 2, 3, 3)
        if label == "sysv-global":
            struct.pack_into("<HH", raw, offsets[".gnu.version"] + 2, 0x8001, 0x8003)
        # In the dual-table case the SysV order deliberately
        # disagrees with the GNU order used by glibc.
        off = offsets[".hash"]
        buckets, count = struct.unpack_from("<II", raw, off)
        if count != 3:
            raise RuntimeError(f"unexpected alias count {count}")
        head, last = (1, 2) if label not in {"sysv21", "gnu12"} else (2, 1)
        for i in range(buckets):
            pos = off + 8 + 4*i
            if struct.unpack_from("<I", raw, pos)[0]:
                struct.pack_into("<I", raw, pos, head)
        chain = off + 8 + 4*buckets
        struct.pack_into("<I", raw, chain + 4*head, last)
        struct.pack_into("<I", raw, chain + 4*last, 0)
    path.write_bytes(raw)


def observe(directory):
    root = ct.CDLL(str(directory / soname("root")), mode=os.RTLD_NOW)
    libs = dict(loaded(root))
    order = [directory / soname(role) for role in ("root", "left", "right")]
    if list(libs) != order:
        raise RuntimeError(f"unexpected object order {libs}")
    address = ct.c_uint64.in_dll(root, "bald_lookup_slot").value
    value = ct.c_uint64.from_address(address).value
    print(address, value, *libs.values())


def run(linker, tmp):
    lines = []
    expected = {
        "plain": 22, "symbolic-tag": 11, "symbolic-flag": 11,
        "version": 11, "hidden-request": 22, "weak-requirement": 11,
        "weak": 11, "dynamic-weak": 22, "common": 11,
        "sysv12": 11, "sysv21": 12, "gnu12": 12,
        "sysv-hidden": 22, "sysv-ambiguous": 22,
        "sysv-global": 11, "hidden-global": 22,
    }
    for case, target in expected.items():
        directory = tmp / case
        build(linker, directory, case)
        env = dict(os.environ, LD_LIBRARY_PATH=str(directory))
        env.pop("LD_DYNAMIC_WEAK", None)
        mode = "normal"
        if case == "dynamic-weak":
            env["LD_DYNAMIC_WEAK"] = "1"
            mode = "dynamic"
        observed = subprocess.check_output(
            [sys.executable, __file__, "--observe", directory], env=env, text=True)
        address, value, *biases = observed.split()
        if int(value) != target:
            raise RuntimeError(f"{case}: expected {target} but loaded {value}")
        fields = [case, mode, address]
        for role, bias in zip(("root", "left", "right"), biases, strict=True):
            fields.extend((str(directory / soname(role)), bias))
        lines.append("\t".join(fields))
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynInterposition.lean"], text=True,
                   input="\n".join(lines), check=True)
    print(f"Interposition matched glibc on {len(lines)} cases")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--observe", type=Path)
    args = parser.parse_args()
    if args.observe:
        observe(args.observe)
    else:
        with tempfile.TemporaryDirectory() as folder:
            run(args.linker, Path(folder))
