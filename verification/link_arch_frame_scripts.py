"""Place live frame records before or after the code described by their FDEs."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped, symbol_row
from link_arch_frames import frame_section, functions, language_inputs, read_frames
from link_arch_tools import assemble, execute, reference
from link_reference_tools import require, run


def frame_script(first):
    sections = [".text : { *(.text*) }", ".eh_frame : { *(.eh_frame) }"]
    if first:
        sections.reverse()
    path = Path("frame-layout.ld")
    path.write_text(f"""
SECTIONS {{
  . = 0x440000;
  {sections[0]}
  . = 0x480000;
  {sections[1]}
  frame_size = SIZEOF(.eh_frame);
}}
""")
    return path


def images(args, machine, path, opts):
    reference(args.ref, path, machine, opts)
    yield path
    for tool, ext in [(args.bald, ".bald"), (args.lld, ".lld")]:
        if tool:
            run(tool, "-static", "-o", path+ext, *opts)
            yield path+ext


def inspect(args, target, path, opts, first):
    data = Path(path).read_bytes()
    addr, _, size = frame_section(data)
    entry, = struct.unpack_from("<Q", data, 24)
    require((addr, entry) == ((0x440000, 0x480000) if first else (0x480000, 0x440000)),
            "wrong scripted frame or text address")
    value, = struct.unpack_from("<Q", data, symbol_row(data, b"frame_size")+8)
    require(value == size, "stale compacted size")
    if qemu := shutil.which("qemu-"+target):
        execute(qemu, path, 42)
    return data, read_frames(data)


def check_script_audits(ref, path, opts, data, stale=False):
    Path("no-headers").write_bytes(stripped(data))
    for flag, name in [("--audit", path), ("--audit-stripped", "no-headers")]:
        run(ref, flag, name, *opts, failure="observed bytes" if stale else None)


def script_frames(args):
    for target, machine in [("aarch64", 183), ("riscv64", 243)]:
        objects, rust = language_inputs(args, target)
        for first in [False, True]:
            opts = ["--gc-sections", "-T", frame_script(first), *objects]
            for path in images(args, machine, f"script-frames-{target}-{first}", opts):
                data, rows = inspect(args, target, path, opts, first)
                spans = functions(data)
                require(set(spans) == ({"cxx", "transform"} if rust else {"cxx"}),
                        "frame placement retained dead code")
                require(sorted(spans.values()) == sorted((pc, row[0]) for pc, row in rows.items()),
                        "stale frame after placement")
                check_script_audits(args.ref, path, opts, data)
                _, pos, _ = rows[spans["cxx"][0]]
                audit_damage(args.ref, opts, data, [pos+4, pos+8])

    # The initial PC names a byte of .text through a section symbol.
    # A four-byte deletion before it must move that byte and the FDE.
    obj = assemble(args.clang, "riscv64", "frame-byte", """
.globl _start, target
_start:
    call target
    li a7,93
    ecall
.type target,@function
target:
    li a0,42
    ret
.size target,.-target
.section .eh_frame,"a",@progbits
.p2align 3
.long 16,0
.byte 1,0x7a,0x52,0,1,0x78,1,1,0x1b,12,2,0
.long 16,24
.reloc ., R_RISCV_32_PCREL, .text+16
.long 0,8,0
""", "-march=rv64i", "-mabi=lp64")
    for flag, off in [("--relax", 12), ("--no-relax", 16)]:
        opts = [flag, "--gc-sections", "-T", frame_script(True), obj]
        for path in images(args, 243, "frame-byte"+flag, opts):
            data, rows = inspect(args, "riscv64", path, opts, True)
            target = 0x480000+off
            require(functions(data)["target"] == (target, 8), "wrong shifted function")
            [(pc, (size, _, _))] = rows.items()
            # LLD 23 can leave this addend at the input offset. Only
            # a correctly relocated record may pass either audit.
            stale = path.endswith(".lld") and off == 12 and pc == target+4
            require(size == 8 and (stale or pc == target), "wrong shifted frame")
            check_script_audits(args.ref, path, opts, data, stale)
    print("Scripted compiler frames, GC, section addends and stripped audits passed")
