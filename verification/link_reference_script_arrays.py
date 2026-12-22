"""Check typed array layout, script-defined bounds and GNU priority sorting."""

from pathlib import Path
import re
import struct

from link_reference_arrays import contents, header
from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, execute, require, run, symbols


SCRIPT = """
SECTIONS {
  .text 0x410000 : { *(.text*) }
  . = 0x420000;
  .preinit_array : {
    __preinit_array_start = .;
    KEEP(*(.preinit_array))
    __preinit_array_end = .;
  }
  .init_array : {
    __init_array_start = .;
    KEEP(*(SORT_BY_INIT_PRIORITY(.init_array.*)))
    KEEP(*(.init_array))
    __init_array_end = .;
  }
  .fini_array : {
    __fini_array_start = .;
    KEEP(*(SORT_BY_INIT_PRIORITY(.fini_array.*)))
    KEEP(*(.fini_array))
    __fini_array_end = .;
  }
  .data : { *(.data*) }
  .bss : { *(.bss*) }
}
"""


def compiled_arrays(ref, producers, cc, inputs):
    script = Path("callbacks.ld")
    args = ["-T", script, "-e", "_start", *inputs]
    priority = "SORT_BY_INIT_PRIORITY(.init_array.*)"
    for reverse in (False, True):
        script.write_text(SCRIPT.replace(priority, f"REVERSE({priority})") if reverse else SCRIPT)
        result = 30 if reverse else 42
        callbacks = ["scale", "early", "last"] if reverse else ["early", "scale", "last"]
        for tool, path in images(ref, producers, f"ordered-{cc}-{reverse}", args, result):
            stripped(ref, path, args)
            contents(path, "preinit", 16, ["first"], False)
            contents(path, "init", 14, callbacks, False)
            contents(path, "fini", 15, ["finish", "halve"], False)
            require("never_needed" not in symbols(path), (path, "dormant initializer extracted"))
            if tool != ref:
                continue
            data = path.read_bytes()
            row = header(data, 14)
            off, = struct.unpack_from("<Q", data, row+24)
            for pos in (row+4, row+48, row+56, off):
                bad = bytearray(data)
                if pos == off:
                    bad[off:off+16] = data[off+8:off+16] + data[off:off+8]
                else:
                    bad[pos] ^= 1
                Path("changed-array").write_bytes(bad)
                run(ref, "--check", "changed-array", *args,
                    failure="does not satisfy" if pos == off else "the reference ")
                run(ref, "--audit", "changed-array", *args,
                    failure="observed bytes" if pos == off else "function pointer array")
                if pos == off:
                    run(ref, "--audit-stripped", "changed-array", *args, failure="observed bytes")

        runtime = Path(f"runtime-arrays-{cc}-{reverse}")
        run(ref, "-o", runtime, "--runtime", *args)
        run(ref, "--check", runtime, "--runtime", *args)
        execute(runtime, result)
        contents(runtime, "init", 14, callbacks, False)

    # The ordinary resolver can supply missing endpoints for a complete
    # family at its scripted position, including a reordered array.
    script.write_text(re.sub(r"__\w+_array_\w+ = \.;", "", script.read_text()))
    image = Path(f"implicit-arrays-{cc}")
    run(ref, "-o", image, *args)
    run(ref, "--check", image, *args)
    run(ref, "--audit", image, *args)
    stripped(ref, image, args)
    execute(image, 30)
    contents(image, "init", 14, ["scale", "early", "last"], True)

    for invalid in [
        SCRIPT.replace("KEEP(*(.init_array))", ". = . + 8; KEEP(*(.init_array))"),
        SCRIPT.replace("KEEP(*(.init_array))", "KEEP(*(.fini_array)) KEEP(*(.init_array))"),
        SCRIPT.replace("KEEP(*(.init_array))", "} .init_array : { KEEP(*(.init_array))"),
        SCRIPT.replace(".init_array :", ".wrong :"),
    ]:
        script.write_text(invalid)
        run(ref, "-o", "bad-array-layout", *args, failure="unsupported script")
        require(not Path("bad-array-layout").exists(), "accepted a broken callback range")


def priorities(ref, producers):
    entry = assemble("priority-entry", """
        .globl _start
        _start: mov $60,%eax; mov $42,%edi; syscall
    """)
    parts = []
    for name, suffix in [("hi", "1000"), ("short", "102"), ("padded", "00102"),
                         ("also", "102"), ("lo", "9")]:
        parts.append(assemble("order-"+name, f"""
            .section .text.{name},"ax",@progbits
            .globl {name}
            {name}: ret
            .section .init_array.{suffix},"aw",@init_array
            .balign 8
            .quad {name}
        """))
    script = Path("priority.ld")
    script.write_text("""
        SECTIONS {
          .text 0x410000 : { *(.text*) }
          .init_array 0x420000 : { KEEP(*(SORT_BY_INIT_PRIORITY(.init_array.*))) }
        }
    """)
    args = ["-T", script, "-e", "_start", "--gc-sections", entry, *parts]
    # LLD preserves input order at equal numeric priorities. GNU ld
    # compares names first, then keeps equal names in input order.
    for i, tool in enumerate([ref, *producers]):
        image = Path(f"priority-{i}")
        mode = [] if tool == ref else ["-static"] if tool == "ld.bfd" else ["--flavor", "ld.bfd", "-static"]
        run(tool, *mode, "-o", image, *args)
        run(ref, "--audit", image, *args)
        stripped(ref, image, args)
        data = image.read_bytes()
        row = header(data, 14)
        off, = struct.unpack_from("<Q", data, row+24)
        syms = symbols(image)
        names = ("lo", "padded", "short", "also", "hi")
        require(struct.unpack_from("<5Q", data, off) == tuple(syms[n][0] for n in names),
                (image, "unstable priority order"))
