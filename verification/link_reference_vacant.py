"""Header-only LOADs and page separation for empty script outputs."""

from pathlib import Path
import shutil
import struct

from link_reference_phdr import without_sections
from link_reference_tools import assemble, execute, require, run, symbols


HEADERS = """
PHDRS {
  table PT_PHDR PHDRS FLAGS(4);
  headers PT_LOAD FILEHDR PHDRS FLAGS(4);
  code PT_LOAD FLAGS(5);
  data PT_LOAD FLAGS(6);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  .text 0x401000 : { *(.text) } :code
  .data 0x402000 : { *(.data) } :data
}
"""

ALIGNED = HEADERS.replace("0x401000", "0x400000 + ALIGN(SIZEOF_HEADERS,64)")


EMPTY = """
PHDRS {
  code PT_LOAD FILEHDR PHDRS FLAGS(5);
  data PT_LOAD FLAGS(6);
  spare PT_LOAD FLAGS(4);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  .text 0x400000 + SIZEOF_HEADERS : { *(.text) } :code
  .data 0x402000 : { *(.data) } :data
  .reserved 0x402080 (NOLOAD) : { *(.bss*) } :spare
}
"""


def check_header_padding(ref, image, args):
    # Deliberately leave 40 bytes between the read-only table and RX
    # payload. Both mmap operations must start on the same file page.
    start = 64 + 5*56
    aligned = (start + 63) // 64 * 64
    text = 64 + 2*56
    off, addr, _, size = struct.unpack_from("<4Q", image, text+8)
    require((off, addr) == (aligned, 0x400000+aligned), (off, addr))
    require(image[start:off] == bytes(off-start), "nonzero header padding")
    for remap in (True, False):
        bad = bytearray(image)
        if remap:
            # Preserve congruence and duplicate all instructions on a
            # new file page. That page does not contain the ELF header.
            other = (len(bad) + 4095) // 4096 * 4096 + off
            bad.extend(bytes(other - len(bad)))
            bad.extend(image[off:off+size])
            struct.pack_into("<Q", bad, text+8, other)
        else:
            # Extra readable payload in the first LOAD cannot acquire
            # executable permissions just because it precedes the code.
            struct.pack_into("<QQ", bad, 64+56+32, off, off)
        run(ref, "--audit-stripped", without_sections(bad), *args, failure="load map")
    return 2


def check_vacant(ref, linkers, gnu):
    obj = assemble("read-header", """
        .globl _start
        _start:
            movzbl __ehdr_start(%rip),%edi
            sub $127,%edi
            add value(%rip),%edi
            mov $60,%eax
            syscall
        .data
        value: .long 42
    """)
    script = Path("vacant.ld")
    args = ["-T", script, obj]
    native = linkers[len(gnu):]
    family = list(native)
    if lld := shutil.which("ld.lld"):
        family.append([lld, "--build-id=none", "-static", "-e", "_start"])
    # LLD omits a vacant LOAD. Bald keeps the explicitly tagged empty
    # input. GNU ld uses address zero for both of these empty cases.
    images = [
        (HEADERS, 0x400000, None, family),
        (HEADERS.replace("0x401000", "0x400000 + SIZEOF_HEADERS"), 0x400000, None, family),
        (HEADERS.replace("0x40", "0x42"), 0x420000, None, family),
        (EMPTY, 0x403000, 0x402080, native),
        (EMPTY.replace("0x402080", "0x407000"), 0x407000, 0x407000, native),
        (EMPTY.replace("spare PT_LOAD", "spare PT_LOAD AT(0x808000)"), 0x403000, 0x808000, native),
        (ALIGNED, 0x400000, None, family),
    ]
    external = 0
    changes = 0
    for i, (source, addr, physical, others) in enumerate(images):
        script.write_text(source)
        for k, tool in enumerate([[ref], *others]):
            out = Path(f"vacant-{i}-{k}")
            run(*tool, "-o", out, *args)
            execute(out, 42)
            raw = out.read_bytes()
            if physical is None:
                size = 64 + 56*5
                table = struct.unpack_from("<II6Q", raw, 64)
                require(table == (6, 4, 64, addr+64, addr+64, size-64, size-64, 8), (out, table))
                header = struct.unpack_from("<II6Q", raw, 64+56)
                require(header == (1, 4, 0, addr, addr, size, size, 4096), (out, header))
            else:
                load = struct.unpack_from("<II6Q", raw, 64+2*56)
                require(load[:2] == (1, 4) and load[2] % 4096 == 0 and
                        load[3:] == (addr, physical, 0, 0, 4096), (out, load))
            if k == 0:
                run(ref, "--check", out, *args)
            else:
                external += 1
            run(ref, "--audit", out, *args)
            run(ref, "--audit-stripped", without_sections(raw), *args)
        if source == ALIGNED:
            changes += check_header_padding(ref, Path(f"vacant-{i}-0").read_bytes(), args)
        if i in (2, 4):
            new = Path(f"repaired-vacant-{i}")
            run(ref, "--repair", f"vacant-{i-1}-0", "-o", new, *args)
            require(new.read_bytes() == Path(f"vacant-{i}-0").read_bytes(), new)
        if i not in (0, 3):
            continue
        raw = Path(f"vacant-{i}-0").read_bytes()
        for j in range(3):
            corrupt = bytearray(raw)
            if physical is None:
                # Break the table view, load size or physical address.
                pos = (64+16, 64+56+32, 64+56+24)[j]
                corrupt[pos] ^= 1
            else:
                pos = 64+2*56
                if j == 0:
                    # Preserve congruence and disjoint extents. Mapping
                    # this empty LOAD could still replace the value page.
                    struct.pack_into("<QQ", corrupt, pos+8, 0x1080, 0x402080)
                else:
                    corrupt[pos+(24 if j == 1 else 40)] ^= 1
            bad = Path("vacant-corrupt")
            bad.write_bytes(corrupt)
            run(ref, "--check", bad, *args, failure="declared layout")
            reason = stripped = "declared program header mismatch"
            if physical is None and j == 1:
                reason, stripped = "expected static PT_LOAD layout", "load map"
            elif physical is not None and j == 0:
                reason = stripped = "load map"
            run(ref, "--audit", bad, *args, failure=reason)
            run(ref, "--audit-stripped", without_sections(corrupt), *args, failure=stripped)
            changes += 1
    # A tag on a description with no matching input must pass through
    # intervening empty outputs to the next live contribution.
    script.write_text("""
        PHDRS {
          code PT_LOAD FILEHDR PHDRS FLAGS(5);
          data PT_LOAD FLAGS(6);
          stack PT_GNU_STACK FLAGS(6);
        }
        SECTIONS {
          .text 0x400000 + SIZEOF_HEADERS : { *(.text) } :code
          .optional 0x401000 : { *(.missing) } :data
          .optional2 : { *(.also_missing) }
          .data 0x402000 : { *(.data) }
        }
    """)
    for k, tool in enumerate([[ref], *gnu, *family]):
        out = Path(f"inherited-vacant-{k}")
        run(*tool, "-o", out, *args)
        execute(out, 42)
        run(ref, "--audit", out, *args)
        run(ref, "--audit-stripped", without_sections(out.read_bytes()), *args)
        if k:
            external += 1
        else:
            run(ref, "--check", out, *args)
    # An empty executable LOAD adds no bytes to either boundary.
    end = assemble("vacant-end", """
        .global _start
        _start: mov $60,%eax; mov $42,%edi; syscall
        .data
        .quad _end, _etext
    """)
    script.write_text(EMPTY.replace("spare PT_LOAD FLAGS(4)", "spare PT_LOAD FLAGS(5)"))
    args = ["-T", script, end]
    run(ref, "-o", "vacant-end", *args)
    for mode in ("--check", "--audit", "--audit-stripped"):
        run(ref, mode, "vacant-end", *args)
    table = symbols("vacant-end")
    require(table["_end"][0] == 0x402010 and table["_etext"][0] == 0x400000+64+56*4+12, table)
    return external, changes
