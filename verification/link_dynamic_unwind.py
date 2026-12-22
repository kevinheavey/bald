"""Compare the physical unwind tables of different ET_DYN layouts."""

from pathlib import Path
import os
import struct
import subprocess

from link_reference_frame_audit import without_sections
from link_reference_tools import assemble, at, require, run


def records(data):
    ph, = struct.unpack_from("<Q", data, 32)
    n, = struct.unpack_from("<H", data, 56)
    [header] = [h for h in struct.iter_unpack("<II6Q", data[ph:ph+56*n]) if h[0] == 0x6474e550]
    pos, base = header[2:4]
    count, = struct.unpack_from("<I", data, pos+8)
    for i in range(count):
        key = pos+12+8*i
        start, record = struct.unpack_from("<ii", data, key)
        yield base+start, key, at(data, base+record)


def compare(ref, out, args, alternatives=()):
    image = out.read_bytes()
    data = without_sections(image)
    stripped = out.parent / "bare" / out.name
    stripped.parent.mkdir(exist_ok=True)
    stripped.write_bytes(data)
    run(ref, "--compare-unwind", out, *args)
    if alternatives:
        args = [*args, "--against", *alternatives]
    run(ref, "--compare-unwind", stripped, *args)
    for pc, key, fde in records(data):
        size, = struct.unpack_from("<I", data, fde)
        # A shifted FDE/key pair still agrees internally. The original
        # placement and code extent must rule it out.
        for positions in [[key+4], [fde+4], [fde+12], [fde+17], [key, fde+8], [at(data, pc)]]:
            bad = bytearray(data)
            for p in positions:
                if len(positions) == 1:
                    bad[p] ^= 1
                else:
                    delta, = struct.unpack_from("<i", data, p)
                    struct.pack_into("<i", bad, p, delta+1)
            Path("changed").write_bytes(bad)
            run(ref, "--compare-unwind", "changed", *args, failure="uncaught exception")
        if b"\x0f\x0b\x77\x08" in data[fde+17:fde+size+4]:
            # A GNU PLT frame needs both the exact rule and its stubs.
            for p in [fde+size+3, at(data, pc+16)+12]:
                bad = bytearray(data)
                bad[p] ^= 1
                Path("changed").write_bytes(bad)
                run(ref, "--compare-unwind", "changed", *args, failure="uncaught exception")


START = """
    .globl _start
    .type _start,@function
_start:
    .cfi_startproc
    call first@PLT
    mov %eax,%ebx
    call second@PLT
    add %ebx,%eax
    mov %eax,%edi
    mov $60,%eax
    syscall
    .cfi_endproc
    .size _start,.-_start
"""


def pie(ref, tools):
    run("gcc", "-O2", "-fPIC", "-fasynchronous-unwind-tables", "-x", "c", "-c", "-o", "both.o", "-",
        source="int first(void) { return 18; } int second(void) { return 24; }")
    sources = [START, START.replace("call ", "call *").replace("@PLT", "@GOTPCREL(%rip)")]
    starts = [assemble(f"entry-{i}", s) for i, s in enumerate(sources)]
    for tool in tools:
        root = Path(tool).name
        dso = Path(root, "libboth.so")
        flags = [] if tool == ref else ["--eh-frame-hdr", "--hash-style=both"]
        create = ["-shared", "-soname", dso.name, "both.o"]
        run(tool, "-o", dso, *flags, *create)
        compare(ref, dso, create)
        for i, start in enumerate(starts):
            out = Path(root, f"entry-{i}")
            inputs = ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", start]
            run(tool, "-o", out, *flags, *inputs, dso)
            other = Path(root, "bare", dso.name)
            args = [*inputs, Path(ref.name, dso.name)]
            compare(ref, out, args, [other])
            for now in ["", "1"]:
                image = Path(root, "bare", out.name)
                image.chmod(0o755)
                env = dict(os.environ, LD_LIBRARY_PATH=str(image.parent.resolve()), LD_BIND_NOW=now)
                result = subprocess.run([image.resolve()], env=env, timeout=10, capture_output=True)
                require(result.returncode == 42, (image, result))
            # An alternate provider with a matching SONAME and all
            # expected functions still has to deliver the same code.
            bad = bytearray(other.read_bytes())
            pc, _, _ = next(records(bad))
            bad[at(bad, pc)] ^= 1
            Path("wrong.so").write_bytes(bad)
            run(ref, "--compare-unwind", out, *args, "--against", "wrong.so", failure="different called functions")
