"""Run mixed GOT, local-exec TLS and GC'd frames in static x86-64 PIEs."""

import argparse
from contextlib import chdir
from pathlib import Path
import re
import shutil
import struct
import tempfile

from link_pic import at_bias, damage, decode_relr, section, without_tables
from link_pic_alignment import first_load, property_views
from link_pic_script_pie import dynamic_views, verify
from link_reference_notes import CET
from link_reference_unwind import index
from link_reference_tls import START, rows, tls_header
from link_reference_tools import assemble, at, execute, named_sections, require, run, symbols
from link_repair_cli import History


# AT_PHDR points to the program table in the first header LOAD. Its
# page minus the link-time p_vaddr gives the bias for the TLS template.
REBASED = START.replace("ph:", """
    mov %rbx,%r14
    and $-4096,%r14
    sub 16(%rbx),%r14
ph:""").replace("mov 16(%rbx),%rsi", "mov 16(%rbx),%rsi; add %r14,%rsi")

FUNCTIONS = """
    .section .text.dead,"ax"
    .globl dead
    dead:
        .cfi_startproc
        ud2
        .cfi_endproc
    .section .text.test,"ax"
    .globl test
    test:
        .cfi_startproc
        mov target@GOTPCREL(%rip),%rcx
        mov %fs:ptr@tpoff,%rdx
        cmp %rcx,%rdx
        jne .Lbad
        mov offsets(%rip),%r8
        mov %fs:(%r8),%eax
        cmp %fs:counter@tpoff,%eax
        jne .Lbad
        incq %fs:counter@tpoff
        add (%rdx),%eax
        ret
    .Lbad: ud2
        .cfi_endproc
    .data
    .globl offsets
    offsets: .quad counter@tpoff
    .section .tdata,"awT",@progbits
    .balign 16
    .globl ptr
    .type ptr,@tls_object
    ptr: .quad target
    .size ptr,.-ptr
    .section .tbss,"awT",@nobits
    .balign 8
    .globl counter
    .type counter,@tls_object
    counter: .skip 8
    .size counter,.-counter
"""

SCRIPT = """SECTIONS {
    . = ALIGN(0x500000 + SIZEOF_HEADERS, 4096);
    .text : { *(.text .text.*) }
    .eh_frame 0x520000 : { *(.eh_frame) }
    .eh_frame_hdr : { *(.eh_frame_hdr) }
    .tdata 0x540000 : { *(.tdata) }
    .tbss : { *(.tbss) }
    . = 0x560000;
    .got : { *(.got) }
    .data : { *(.data) }
    .bss : { *(.bss) }
}"""


def inspect(ref, out, opts, pie, relaxed, packed):
    data = out.read_bytes()
    syms = symbols(out)
    require("dead" not in syms, "collected function still present")
    pos, start, size, total, align = tls_header(data)
    require((size, total, align) == (8, 16, 16), "unexpected TLS template")
    values = {n: value for n, kind, _, value, _, _ in rows(data) if kind == 6}
    require(values["ptr"] == 0 and values["counter"] == 8, "wrong module offsets")
    off = at(data, syms["offsets"][0])
    require(struct.unpack_from("<q", data, off)[0] == -8, "incorrect TPOFF64")
    require(struct.unpack_from("<Q", data, start)[0] == syms["target"][0], "wrong TLS initializer")
    base, header, length = section(data, ".eh_frame_hdr")
    count, delta = struct.unpack_from("<Ii", data, header+8)
    require(length == 20 and count == 1 and base + delta == syms["test"][0], "wrong unwind index")
    fdes = re.findall(r"FDE.*pc=([0-9a-f]+)\.\.([0-9a-f]+)", run("readelf", "-wf", out))
    require(len(fdes) == 1 and int(fdes[0][0], 16) == syms["test"][0], "wrong retained FDE")
    damage(ref, opts, data, pos+32, start, header+12, off, section(data, ".eh_frame")[1])
    if not pie:
        return
    if "-T" in opts:
        verify(ref, opts, out, data, without_tables)
    sites = [section(data, ".tdata")[0]]
    if relaxed:
        require(not list(named_sections(data, ".got")), "unexpected slot")
    else:
        sites.append(section(data, ".got")[0])
    if packed:
        require(decode_relr(data) == sorted(sites), "wrong RELR sites")
    else:
        _, first, n = section(data, ".rela.dyn")
        require(n == len(sites)*24 and
                [struct.unpack_from("<Q", data, i)[0] for i in range(first, first+n, 24)]
                == sorted(sites), "wrong RELA sites")
    for bias in (-0x200000, 0x40000000, 0x2000000000):
        at_bias(data, bias)


def compact_without_tls(ref):
    # The only reason to switch away from the plain profile is the
    # discarded neighbor of a live FDE in the same input section.
    obj = assemble("compact", """
        .section .text.dead,"ax"
        .globl dead
        dead:
            .cfi_startproc
            ud2
            .cfi_endproc
        .section .text.live,"ax"
        .globl _start
        _start:
            .cfi_startproc
            mov answer@GOTPCREL(%rip),%rcx
            mov (%rcx),%edi
            mov $60,%eax
            syscall
            .cfi_endproc
        .data
        .globl answer
        answer: .long 42
    """)
    h = History(ref)
    for mode in ([], ["-static-pie"]):
        opts = [*mode, "--no-relax", "--gc-sections", obj]
        path = h.edit(opts)
        execute(path, 42)
        data = path.read_bytes()
        syms = symbols(path)
        require("dead" not in syms, "dead symbol retained")
        va, pos, size = section(data, ".eh_frame_hdr")
        count, delta = struct.unpack_from("<Ii", data, pos+8)
        require(size == 20 and count == 1 and va + delta == syms["_start"][0],
                "frame GC did not trigger the combined planner")
        h.edit(["--eh-frame-hdr", *opts], same=True)
        if mode:
            require(decode_relr(data) == [section(data, ".got")[0]], "orphan frame pointer")
            at_bias(data, -0x200000)


def tls_direct(ref):
    # A local-exec offset alone needs neither an absolute relocation
    # nor a bootstrap. Also exercise a template with no file contents.
    entry = assemble("tls-direct", REBASED)
    h = History(ref)
    for zero in (False, True):
        body = ".tbss,\"awT\",@nobits" if zero else ".tdata,\"awT\",@progbits"
        obj = assemble("tls-data", f"""
            .globl test
            test:
                mov %fs:value@tpoff,%eax
                incl %fs:value@tpoff
                add ${42 if zero else 0},%eax
                ret
            .section {body}
            .balign 32
            .type value,@tls_object
            value: {'.zero 4' if zero else '.long 42'}
            .size value,.-value
        """)
        args = ["-static-pie", entry, obj]
        path = h.edit(args)
        execute(path, 42)
        data = path.read_bytes()
        require(tls_header(data)[2:] == (0 if zero else 4, 4, 32), "wrong local-exec template")
        require(struct.unpack_from("<Q", data, 24)[0] == symbols(path)["_start"][0], "unexpected bootstrap")
        for name in (".relr.dyn", ".rela.dyn", ".pic.start", ".got", ".eh_frame_hdr"):
            require(not list(named_sections(data, name)), ("unexpected generated section", name))
        at_bias(data, -0x200000)
        at_bias(data, 0x2000000000)
        h.edit(["--runtime", *args], same=True)

        # No startup code or unwind stream is required. Even the
        # all-zero template has a fixed position in the script.
        script = Path("direct.ld")
        script.write_text(SCRIPT.replace(".tbss :", ".tbss 0x540000 :") if zero else SCRIPT)
        placed = ["-T", script, *args]
        path = h.edit(placed)
        execute(path, 42)
        raw = path.read_bytes()
        pos = tls_header(raw)[0]
        require(struct.unpack_from("<Q", raw, pos+16)[0] == 0x540000, "direct TLS position")
        verify(ref, placed, path, raw, without_tables)
        script.write_text(script.read_text().replace("0x540000", "0x548000"))
        verify(ref, placed, path, raw, without_tables, reject=True)


def compiled_tls(ref, others, cc):
    fixed = assemble("compiler-fixed", START + CET)
    target = assemble("compiler-target", ".data; .globl target; target: .long 42" + CET)
    obj = "compiler.o"
    run(cc, "-O2", "-fPIC", "-ffreestanding", "-ftls-model=local-exec",
        "-ffunction-sections", "-fdata-sections", "-fasynchronous-unwind-tables",
        "-fcf-protection=branch", "-c", "-x", "c", "-o", obj, "-", source="""
        extern int target;
        __thread int *slot = &target;
        __thread int hits;
        int dead(void) { return hits; }
        int test(void) {
            int *p = slot;
            if (p != &target) return 125;
            return *p + hits++;
        }
    """)
    disassembly = run("objdump", "-drw", obj)
    uses = [line for line in disassembly.splitlines() if "GOTPCREL" in line]
    require(uses and "TPOFF32" in disassembly, "missing compiler relocations")
    # A compiler can compare against the slot as well as load it. Even
    # REX_GOTPCRELX on the CMP still requires the shared slot after relaxation.
    indirect = any("REX_GOTPCRELX" not in line or not re.search(r"\bmovq?\b", line)
                   for line in uses)
    common = ["--gc-sections", "--eh-frame-hdr"]
    for ld in others:
        out = Path("control-" + Path(ld).name)
        run(ld, "-static", "-o", out, *common, fixed, obj, target)
        execute(out, 42)
    h = History(ref)
    # Above 4 MiB the header load moves to zero. Both property views
    # must follow it while the TLS template keeps its own alignment.
    for relaxation, width in (("--no-relax", 8192), ("--relax", 8192), ("--relax", 8 << 20)):
        entry = assemble("compiler-start", f".bss; .balign {width}\n" + REBASED + CET)
        args = ["-static-pie", "--gc-sections", relaxation, entry, obj, target]
        out = h.edit(args)
        execute(out, 42)
        data = out.read_bytes()
        syms = symbols(out)
        require("dead" not in syms, "discarded compiler FDE retained")
        first = first_load(data, width)
        if width > 1 << 22:
            require(struct.unpack_from("<Q", data, first+16)[0] == 0, "misplaced header load")
            require(len(data) < width, "aligned BSS gap became file data")
        property_views(data, first)
        index(out, ["test"])
        sites = [section(data, ".tdata")[0]]
        if relaxation == "--no-relax" or indirect:
            address, pos, size = section(data, ".got")
            require(size == 8 and struct.unpack_from("<Q", data, pos)[0] == syms["target"][0],
                    "compiler references did not share the winning address")
            sites.append(address)
        else:
            require(not list(named_sections(data, ".got")), "unrelaxed compiler GOT")
        require(decode_relr(data) == sorted(sites), "TLS offsets must stay fixed")
        at_bias(data, -0x200000 if width == 8192 else 0x40000000)
        at_bias(data, 0x2000000000)


def rom_dynamic(ref, common, entry):
    script = Path("mixed-rom.ld")
    layout = SCRIPT.replace("\n}", "\n    .dynamic 0x580000 : AT(0x680000) { *(.dynamic) }\n}")
    script.write_text(layout)
    args = ["-T", script, *common, "--no-relax", "-static-pie", entry, "libtest.a"]
    image = Path("mixed-rom")
    run(ref, "-o", image, *args)
    run(ref, "--check", image, *args)
    execute(image, 42)
    raw = image.read_bytes()
    verify(ref, args, image, raw, without_tables)
    view, load, lma = dynamic_views(raw, None)
    require(section(raw, ".dynamic")[0] == 0x580000 and lma == 0x680000,
            "scripted runtime PIE lost the load address")
    tls, start, *_ = tls_header(raw)
    header = section(raw, ".eh_frame_hdr")[1]
    frame = section(raw, ".eh_frame")[1]
    broken = Path("mixed-broken")
    for pos in (view+24, load+24, tls+32, start, header+12, frame+32):
        bad = bytearray(raw)
        bad[pos] ^= 1
        broken.write_bytes(bad)
        verify(ref, args, broken, bad, without_tables, reject=True)
        repaired = Path(f"mixed-fixed-{pos}")
        run(ref, "--repair", broken, "-o", repaired, *args)
        require(repaired.read_bytes() == raw, ("runtime PIE repair", pos))

    # Agreement between the two headers alone cannot justify a new AT.
    script.write_text(layout.replace("0x680000", "0x690000"))
    verify(ref, args, image, raw, without_tables, reject=True)
    moved = Path("mixed-moved")
    run(ref, "--repair", image, "-o", moved, *args)
    fresh = Path("mixed-fresh")
    run(ref, "-o", fresh, *args)
    changed = moved.read_bytes()
    require(raw != changed == fresh.read_bytes(), "stale dynamic load address")
    require(dynamic_views(changed, None)[2] == 0x690000, "failed to move runtime PIE")
    verify(ref, args, moved, changed, without_tables)
    execute(moved, 42)


def exercise(ref, others):
    tls_direct(ref)
    for cc in ("gcc", "clang"):
        if shutil.which(cc):
            compiled_tls(ref, others, cc)
    compact_without_tls(ref)
    entry = assemble("start", REBASED)
    fixed = assemble("control", START)
    functions = assemble("functions", FUNCTIONS)
    target = assemble("target", ".data; .globl target; target: .long 42")
    run("ar", "rcsT", "libtest.a", functions, target)
    common = ["--gc-sections", "--eh-frame-hdr"]
    for ld in others:
        path = Path("fixed-" + Path(ld).name)
        run(ld, "-static", "-o", path, *common, "--no-relax", fixed, "libtest.a")
        execute(path, 42)
    script = Path("mixed.ld")
    script.write_text(SCRIPT)
    h = History(ref)
    for layout in ([], ["-T", script]):
        for pie, packed in [(False, False), (True, True), (True, False)]:
            for relaxed in (False, True):
                opts = [*layout, *common, "--relax" if relaxed else "--no-relax"]
                if pie:
                    opts.extend(["-static-pie", "-z", "pack-relative-relocs" if packed
                                 else "nopack-relative-relocs"])
                opts.extend([entry, "libtest.a"])
                path = h.edit(opts)
                execute(path, 42)
                inspect(ref, path, opts, pie, relaxed, packed)
                implicit = [x for x in opts if x != "--eh-frame-hdr"]
                h.edit(implicit, same=True)
    rom_dynamic(ref, common, entry)
    # The type on an undefined reference is checked against the winner.
    bad = assemble("inconsistent", """
        .globl _start
        _start: mov counter@GOTPCREL(%rip),%rax; ud2
    """)
    h.reject(["-static-pie", "--runtime", bad, "libtest.a"], "inconsistent TLS symbol")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    linker = args.ref.resolve()
    others = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        exercise(linker, others)
    print("runtime PIC, rebased TLS templates, independent thread blocks and compact FDEs passed")
