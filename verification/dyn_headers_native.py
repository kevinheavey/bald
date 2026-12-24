"""Link program-header and allocation fixtures for every Bald ELF target."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

from dyn_abi import object_file, target_records
from lean_replay import lean_command
from proof_mir import check


def targets(tmp):
    for record in target_records(tmp).splitlines():
        name, *fields = record.split()
        machine, width, be, flags, rel, _, absolute, _, _ = map(int, fields)
        yield name, object_file(machine, width, be, flags, rel, absolute)


def header_kinds(image):
    """The p_type of each program header of a little-endian ELF64 file."""
    offset, size, count = *struct.unpack_from("<Q", image, 32), *struct.unpack_from("<HH", image, 54)
    return [struct.unpack_from("<I", image, offset + i * size)[0] for i in range(count)]


def native(linker, tmp):
    asm = tmp / "tls.s"
    asm.write_text("""\
.text
.globl _start
_start: ret
.section .tdata,"awT",@progbits
.balign 32
.quad 998
.section .tbss,"awT",@nobits
.zero 25
.section .note.demo,"a",@note
.balign 4
.long 4,4,2
.asciz "ABC"
.long 1
""")
    tls = tmp / "tls.o"
    subprocess.run(["as", "--64", "-o", tls, asm], check=True)
    for flavor in ["ld.bfd", "ld.lld"]:
        cmd = [linker, "--flavor", flavor, "-z", "norelro", "-z", "noexecstack", "--hash-style=sysv"]
        for name, obj in targets(tmp):
            if name == "Ppc64V1" and flavor == "ld.lld":
                continue
            inp = tmp / "data.o"
            inp.write_bytes(obj)
            out = tmp / f"{name}-{flavor}.so"
            flags = ["--be8"] if name == "ArmBe" else []
            if name == "X86" and flavor == "ld.bfd":
                flags = ["-m", "elf_i386"]
            subprocess.run([*cmd, *flags, "--spare-program-headers=2", "-soname", "data.so",
                            "-shared", "-o", out, inp], check=True)
        for style, flags in [("static", []), ("pie", ["-pie", "--dynamic-linker=/ld.so"]),
                             ("shared", ["-shared"])]:
            for spare, extra in [(0, []), (2, ["-s"]), (5, ["-z", "nosectionheader"])]:
                out = tmp / f"{style}-{flavor}-{spare}"
                subprocess.run([*cmd, *flags, *extra, f"--spare-program-headers={spare}",
                                "-o", out, tls], check=True)
        if flavor == "ld.lld":
            # LLD drops PT_PHDR and PT_INTERP from an image that is not paged. The replay models paged ones.
            out = tmp / "unpaged"
            subprocess.run([*cmd, "-n", "-pie", "--dynamic-linker=/ld.so", "-o", out, tls], check=True)
            kinds = header_kinds(out.read_bytes())
            check(1 in kinds and not {3, 6} & set(kinds), f"-n left the headers {kinds}")
            out.unlink()
        bad = subprocess.run([*cmd, "--spare-program-headers=65535", "-o", tmp / "bad", tls],
                             capture_output=True, text=True)
        check(bad.returncode and "too many program headers" in bad.stderr, "accepted extended phnum")
    subprocess.run([*lean_command("DynHeadersReplay"), tmp], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    with tempfile.TemporaryDirectory() as tmp:
        native(parser.parse_args().linker.resolve(), Path(tmp))
