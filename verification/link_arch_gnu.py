"""Mix GNU and LLVM frame conventions in the same static executable."""

from pathlib import Path
import shutil
import struct

from link_arch_frame_scripts import check_script_audits, frame_script
from link_arch_frames import frame_section, functions, read_frames
from link_arch_tools import assemble, execute, reference
from link_reference_tools import require, run


def gnu_function(args, target, func, gcc, cfa=12):
    obj = f"gnu-{func}.o"
    if gcc:
        run(gcc, "-O2", "-ffreestanding", "-fPIC", "-ffunction-sections", "-funwind-tables",
            "-c", "-x", "c", "-o", obj, "-", source=f"""
            extern int helper(int);
            int {func}(int x) {{ return helper(x)+1; }}
        """)
        return obj
    # Keep both CIE formats in routine CI even without cross GCC.
    if target == "aarch64":
        code, reloc = "add w0,w0,2", "R_AARCH64_PREL32"
        header = "1,0x7a,0x52,0,4,0x78,30,1,0x1b,12,31,0"
    else:
        code, reloc = ".option norvc\naddi a0,a0,2", "R_RISCV_32_PCREL"
        header = f"3,0x7a,0x52,0,1,0x7c,1,1,0x1b,{cfa},2,0"
    return assemble(args.clang, target, "gnu-"+func, f"""
.globl {func}
.type {func},%function
{func}:
.Lfunc:
    {code}
    ret
.size {func},.-{func}
.section .eh_frame,"a",%progbits
.p2align 3
.long 16,0
.byte {header}
.long 16,24
.reloc ., {reloc}, .Lfunc
.long 0,8,0
""")


def check_frames(ref, path, machine, inputs):
    image = Path(path).read_bytes()
    funcs = functions(image)
    expected = {"middle", "caller"}
    if inputs[0] == "--no-gc-sections":
        expected.add("discarded")
    rows = read_frames(image)
    require(set(funcs) == expected and set(rows) == {pc for pc, _ in funcs.values()},
            "mixed frame selection")
    formats = {}
    for name, (pc, size) in funcs.items():
        length, pos, _ = rows[pc]
        header = pos+4-struct.unpack_from("<I", image, pos+4)[0]
        formats[name] = header
        require(length == size, "mixed frame range")
        mode = image[header+8], image[header+12], image[header+13]
        llvm, gnu = (((1, 1, 0x7c), (1, 4, 0x78)) if machine == 183 else
                     ((1, 1, 0x78), (3, 1, 0x7c)))
        require(mode == (llvm if name == "caller" else gnu), (name, mode))
    require(len(set(formats.values())) == 2, "CIE sharing")
    if "-T" in inputs:
        # A stripped image needs the script to locate both the mixed
        # frame stream and the unreferenced function it describes.
        check_script_audits(ref, path, inputs, image)
    if "discarded" in funcs:
        last = rows[funcs["discarded"][0]][1]
        for byte in [max(formats.values())+13, last+4, last+8]:
            damaged = bytearray(image)
            damaged[byte] ^= 1
            Path("mixed-damaged").write_bytes(damaged)
            run(ref, "--audit", "mixed-damaged", *inputs, failure="uncaught exception")


def gnu_frames(args):
    for target, machine in [("aarch64", 183), ("riscv64", 243)]:
        qemu = shutil.which("qemu-"+target)
        gcc = shutil.which(target+"-linux-gnu-gcc")
        ld = shutil.which(target+"-linux-gnu-ld")
        code = {"aarch64": "mov w0,39\nbl caller\nmov x8,93\nsvc #0\nhelper: add w0,w0,1",
                "riscv64": "li a0,39\ncall caller\nli a7,93\necall\nhelper: addi a0,a0,1"}[target]
        start = assemble(args.clang, target, "mixed-start", ".globl _start,helper\n_start: "+code+"\nret")
        run(args.clang, "--target="+target+"-linux-gnu", "-O2", "-ffreestanding",
            "-funwind-tables", "-fPIC", "-c", "-x", "c", "-o", "llvm.o", "-", source="""
            extern int middle(int);
            int caller(int v) { return middle(v)+1; }
        """)
        middle = gnu_function(args, target, "middle", gcc)
        dead = gnu_function(args, target, "discarded", gcc)
        for i, order in enumerate([[middle, "llvm.o", dead], ["llvm.o", dead, middle]]):
            modes = [["--gc-sections"], ["--no-gc-sections"]]
            if i == 0:
                modes.append(["--no-gc-sections", "-T", frame_script(False)])
            for case, flags in enumerate(modes):
                inputs = [*flags, start, *order]
                path = f"mixed-frame-{target}-{i}-{case}"
                reference(args.ref, path, machine, inputs)
                check_frames(args.ref, path, machine, inputs)
                if qemu:
                    execute(qemu, path, 42)
                if ld and "-T" not in inputs:
                    # GNU ld can pad each FDE differently, interleave the
                    # CIEs and end right after the last live record.
                    gnu = path + ".gnu"
                    run(ld, "-static", "-z", "separate-code", "-o", gnu, *inputs)
                    run(args.ref, "--audit", gnu, *inputs)
                    if qemu:
                        execute(qemu, gnu, 42)
                    damaged = bytearray(Path(gnu).read_bytes())
                    _, start_offset, _ = frame_section(damaged)
                    damaged[start_offset+28] ^= 1
                    Path("bad-gnu-pc").write_bytes(damaged)
                    run(args.ref, "--audit", "bad-gnu-pc", *inputs, failure="uncaught exception")
                for tool, suffix in [(args.bald, ".bald"), (args.lld, ".lld")]:
                    if tool:
                        run(tool, "-static", "-o", path+suffix, *inputs)
                        run(args.ref, "--audit", path+suffix, *inputs)
                        check_frames(args.ref, path+suffix, machine, inputs)
                        if qemu:
                            execute(qemu, path+suffix, 42)
        if target == "riscv64":
            # Binutils 2.42 emits DW_CFA_def_cfa_register and a padding nop.
            # Replacing the input with DW_CFA_def_cfa must invalidate the audit.
            obj = gnu_function(args, target, "middle", None, cfa=13)
            inputs = ["--gc-sections", start, "llvm.o", obj]
            path = "mixed-frame-register"
            reference(args.ref, path, machine, inputs)
            check_frames(args.ref, path, machine, inputs)
            if qemu:
                execute(qemu, path, 42)
            gnu_function(args, target, "middle", None, cfa=12)
            run(args.ref, "--audit", path, *inputs, failure="uncaught exception")
        print(target, "GCC" if gcc else "GNU assembly fixture", "and Clang mixed CIE checks passed")
