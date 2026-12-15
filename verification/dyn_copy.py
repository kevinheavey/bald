"""Compare x86-64 versioned COPY, GOT preemption and size mismatches with glibc."""

import argparse
from pathlib import Path
import re
import struct
import subprocess
import tempfile


# The first two words report the provider's GOT address and its own
# local storage. The rest is the entire executable's copied object.
CONSUMER = """
.text
.global _start
_start:
    call locate@PLT
    push %rdx
    push %rax
    mov %rsp,%rsi
    mov $1,%eax
    mov $1,%edi
    mov $16,%edx
    syscall
    lea item(%rip),%rsi
    mov $1,%eax
    mov $1,%edi
    mov $24,%edx
    syscall
    mov $60,%eax
    xor %edi,%edi
    syscall
"""

PROVIDER = """
.text
.global locate
.type locate,@function
locate:
    mov item@GOTPCREL(%rip), %rax
    lea .Lcurrent(%rip),%rdx
    ret
.data
.global old_payload
.type old_payload,@object
.symver old_payload,item@BASE,remove
old_payload:
    .fill 40,1,63
.size old_payload,40
.global payload
.type payload,@object
.symver payload,item@@CURRENT,remove
payload:
.Lcurrent:
    .quad item
    .fill 32,1,{size}
.size payload,{size}
"""


def corruptions(tmp):
    exe = tmp / "consumer"
    data = exe.read_bytes()
    sections = subprocess.check_output(["readelf", "-SW", exe], text=True)
    loc = {name: int(off, 16) for name, off in re.findall(
        r"\]\s+(\.\S+)\s+\S+\s+\S+\s+([0-9a-fA-F]+)", sections)}
    row = loc[".rela.dyn"]
    index, = struct.unpack_from("<I", data, row + 12)
    for label, pos in {
        "kind": row+8,
        "site": row,
        "addend": row+16,
        "symbol": row+12,
        "extent": loc[".dynsym"] + 24*index + 23,
        "version": loc[".gnu.version"] + 2*index,
    }.items():
        altered = bytearray(data)
        altered[pos] ^= 1
        (tmp / label).write_bytes(altered)


def run(linker, tmp, style):
    def assemble(obj, source):
        subprocess.run(["as", "--64", "-o", obj], input=source, text=True, cwd=tmp, check=True)

    def link(*args):
        subprocess.run([linker, "-z", "now", "--hash-style=" + style, *args], cwd=tmp, check=True)

    def library(n):
        assemble("lib.o", PROVIDER.format(size=n))
        link("-shared", "-soname", "provider.so", "--version-script", "exports.map",
             "-o", "provider.so", "lib.o")

    (tmp / "exports.map").write_text("BASE {}; CURRENT { global: locate; } BASE;\n")
    assemble("consumer.o", CONSUMER)
    library(24)
    link("--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-o", "consumer", "consumer.o", "provider.so")
    corruptions(tmp)
    for n in [1, 7, 8, 9, 17, 23, 24, 25, 40]:
        library(n)
        live = subprocess.run([tmp / "consumer"], cwd=tmp, env={"LD_LIBRARY_PATH": str(tmp)},
                              capture_output=True, check=True)
        dst, src = struct.unpack_from("<QQ", live.stdout)
        expected = (struct.pack("<Q", dst) + bytes([n])*32)[:min(n, 24)].ljust(24, b"\0")
        if src == dst or live.stdout[16:] != expected:
            raise ValueError(f"unexpected native copy at size {n}: {live.stderr!r}")
        (tmp / f"observed-{n}").write_bytes(live.stdout)
        (tmp / "provider.so").rename(tmp / f"provider-{n}")
    subprocess.run(["lean", "-DwarningAsError=true", "--run", "verification/DynCopyReplay.lean", tmp],
                   check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    for hash_style in ("both", "sysv", "gnu"):
        with tempfile.TemporaryDirectory() as root:
            run(args.linker.resolve(), Path(root), hash_style)
    print("Checked 27 versioned COPY size cases and 18 rejection controls")
