"""Validate empty PT_LOAD rows left after stripping a static executable."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import stripped
from link_arch_tools import assemble, execute, reference
from link_reference_tools import require, run


def empty_loads(args):
    for target, machine, code in [
        ("aarch64", 183, "mov x0,#42\nmov x8,#93\nsvc #0"),
        ("riscv64", 243, "li a0,42\nli a7,93\necall"),
    ]:
        name = "empty-tail-" + target
        obj = assemble(args.clang, target, name, f".globl _start\n_start:\n{code}\n.data\n.bss")
        raw, labels = reference(args.ref, name, machine, [obj])
        phoff, = struct.unpack_from("<Q", raw, 32)
        count, = struct.unpack_from("<H", raw, 56)
        rows = [phoff+56*i for i in range(count)]
        [stack] = [p for p in rows if struct.unpack_from("<I", raw, p)[0] == 0x6474e551]
        vaddr = labels["_start"] + 0x10000
        require(vaddr % 4096 == 0, "unexpected entry alignment")
        qemu = shutil.which("qemu-" + target)
        # Reuse the final header slot to reproduce the GNU strip shape
        # on hosts without a cross-binutils installation.
        for mode, original in [("--audit", raw), ("--audit-stripped", stripped(raw))]:
            boundary = (len(original)+4095)//4096*4096
            require(boundary > len(original), "expected a partial final page")

            def check(offset, address, filesz, memsz, flags, valid=False):
                candidate = bytearray(original)
                struct.pack_into("<IIQQQQQQ", candidate, stack, 1, flags, offset, address,
                                 address, filesz, memsz, 4096)
                path = Path(name + ".edited")
                path.write_bytes(candidate)
                run(args.ref, mode, path, obj, failure=None if valid else "uncaught exception")
                if valid and qemu:
                    path.chmod(0o755)
                    execute(qemu, str(path), 42)

            check(boundary, vaddr, 0, 0, 6, True)
            check(boundary, vaddr, 1, 1, 6)
            check(boundary, vaddr, 0, 1, 6)
            check(boundary, vaddr, 1, 0, 6)
            check(boundary+4, vaddr+4, 0, 0, 6)
            check(boundary+4096, vaddr, 0, 0, 6)
            check(boundary, vaddr+4, 0, 0, 6)
            check(boundary, vaddr, 0, 0, 7)
            check(boundary, 0, 0, 0, 6)

        tool = shutil.which(target + "-linux-gnu-strip")
        if args.bald and tool and "--strip-section-headers" in run(tool, "--help"):
            run(args.bald, "-static", "-o", name+".bald", obj)
            run(tool, "--strip-section-headers", "-o", name+".gnu", name+".bald")
            run(args.ref, "--audit-stripped", name+".gnu", obj)
            if qemu:
                execute(qemu, name+".gnu", 42)
    print("Empty stripped loads, nonempty bounds, permissions and page limits passed")
