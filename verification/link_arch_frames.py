"""Cross-language links and frame ranges after GC and RV64 relaxation."""

from pathlib import Path
import shutil
import struct
import subprocess

from link_arch_tools import assemble, execute, reference, reject, word
from link_reference_tools import at, require, run, symbol_table, symbol_table_header


def frame_section(data):
    _, rows = symbol_table_header(data)
    pool = rows[struct.unpack_from("<H", data, 62)[0]]
    first, = struct.unpack_from("<Q", data, pool+24)
    for p in rows:
        i = first + struct.unpack_from("<I", data, p)[0]
        if data[i:data.index(0, i)] == b".eh_frame":
            return struct.unpack_from("<QQQ", data, p+16)
    raise AssertionError("missing .eh_frame")


def functions(data):
    start, length, names = symbol_table(data)
    rows = {}
    for p in range(start, start+length, 24):
        name, info, _, section, value, size = struct.unpack_from("<IBBHQQ", data, p)
        if info == 0x12 and section and size:
            i = names+name
            rows[data[i:data.index(0, i)].decode()] = (value, size)
    return rows


def read_frames(data):
    addr, start, size = frame_section(data)
    require(at(data, addr) == start, "frame section outside loads")
    offset = 0
    entries = {}
    headers = {}
    while offset + 4 < size:
        pos = start+offset
        n, back, delta, length = struct.unpack_from("<IIiI", data, pos)
        if back == 0:
            code = data[pos+8:pos+20]
            require(n == 16 and code not in headers.values(), "invalid or duplicate CIE")
            headers[offset] = code
            offset += 20
            continue
        require(n >= 13 and offset+4+n <= size and offset+4-back in headers, "broken FDE chain")
        pc = addr + offset+8 + delta
        require(pc not in entries and length > 0, "duplicate or empty FDE")
        entries[pc] = (length, pos, data[pos+17:pos+4+n])
        offset += 4+n
    require(offset+4 == size and data[start+offset:start+size] == bytes(4), "missing terminator")
    return entries


def rust_compiler(target):
    # Locate the repository toolchain even when tests run in a temporary directory.
    rustc = shutil.which("rustc")
    if not rustc:
        return None
    root = Path(__file__).resolve().parents[1]
    out = subprocess.run([rustc, "--print", "sysroot"], cwd=root, capture_output=True,
                         text=True, timeout=60)
    if out.returncode:
        return None
    sysroot = Path(out.stdout.strip())
    lib = sysroot / "lib/rustlib" / target / "lib"
    return sysroot / "bin/rustc" if any(lib.glob("libcore-*.rlib")) else None


def language_inputs(args, target):
    start = {"aarch64": "mov w0,38\nbl cxx\nmov x8,93\nsvc #0",
             "riscv64": "li a0,38\ncall cxx\nli a7,93\necall"}[target]
    first = assemble(args.clang, target, "language-entry", f"""
.globl _start, source
_start: {start}
source: ret
""")
    run(args.clang, "--target=" + target + "-linux-gnu", "-O2", "-ffreestanding", "-fPIC",
        "-fno-exceptions", "-fno-rtti", "-ffunction-sections", "-funwind-tables",
        "-c", "-x", "c++", "-o", "language.o", "-", source="""
        extern "C" int transform(int);
        template<class T> T plusone(T x) { return x+1; }
        extern "C" int cxx(int v) { return plusone(transform(v)); }
        extern "C" int dead() { return 123; }
    """)
    triple = ("aarch64" if target == "aarch64" else "riscv64gc") + "-unknown-linux-gnu"
    rustc = rust_compiler(triple)
    if rustc:
        run(rustc, "--edition=2024", "--crate-type=lib", "--target", triple, "--emit=obj",
            "-Copt-level=2", "-Cpanic=abort", "-Cforce-unwind-tables=yes", "-Crelocation-model=pic",
            "-o", "transform.o", "-", source="""
            #![no_std]
            unsafe extern "C" { fn source(v: i32) -> i32; }
            #[unsafe(no_mangle)]
            pub extern "C" fn transform(v: i32) -> i32 { unsafe { source(v) }.wrapping_add(3) }
            #[unsafe(no_mangle)]
            pub extern "C" fn dead_rust() -> i32 { 100 }
        """)
    else:
        code = "add w0,w0,3" if target == "aarch64" else "addi a0,a0,3"
        assemble(args.clang, target, "transform", f".globl transform\ntransform: {code}\nret")
    return [first, "language.o", "transform.o"], bool(rustc)


def frames(args):
    for target, machine in [("aarch64", 183), ("riscv64", 243)]:
        qemu = shutil.which("qemu-" + target)
        objects, rust = language_inputs(args, target)
        for mode in ["--gc-sections", "--no-gc-sections", "--no-relax"]:
            inputs = [mode, *objects]
            path = f"frames-{target}{mode}"
            image, _ = reference(args.ref, path, machine, inputs)
            spans = functions(image)
            names = {"cxx"}
            if rust:
                names.add("transform")
            if mode != "--gc-sections":
                names.add("dead")
                if rust:
                    names.add("dead_rust")
            rows = read_frames(image)
            require(set(spans) == names and sorted(spans.values()) ==
                    sorted((pc, record[0]) for pc, record in rows.items()), "stale FDE ranges")
            _, pos, _ = rows[spans["cxx"][0]]
            for byte in [pos, pos+4, pos+8, pos+12, pos+17]:
                bad = bytearray(image)
                bad[byte] ^= 1
                Path("frame-bad").write_bytes(bad)
                run(args.ref, "--check", "frame-bad", *inputs, failure="does not satisfy")
                run(args.ref, "--audit", "frame-bad", *inputs, failure="uncaught exception")
            if qemu:
                execute(qemu, path, 42)
            if mode == "--gc-sections":
                for tool, ext in [(args.bald, ".bald"), (args.lld, ".lld")]:
                    if tool:
                        run(tool, "-static", "-o", path+ext, *inputs)
                        run(args.ref, "--audit", path+ext, *inputs)
                        if qemu:
                            execute(qemu, path+ext, 42)

        raw = Path("language.o").read_bytes()
        _, start, _ = frame_section(raw)
        for rel, reason in [(9, "frame CIE"), (24, "FDE header"), (28, "FDE header"),
                            (36, "FDE header")]:
            changed = bytearray(raw)
            changed[start+rel] ^= 1
            Path("broken-frame.o").write_bytes(changed)
            reject(args.ref, reason, objects[0], "broken-frame.o", objects[2])
        print(target, "C++ and Rust" if rust else "C++ (no Rust cross target)",
              "live frames, independent audits and corruption checks passed")

    # A variable-width call moves a CFA advance inside the record.
    # The second example uses a two-byte DW_CFA_advance_loc1 instruction.
    for count in [0, 36]:
        frame = assemble(args.clang, "riscv64", f"advance-{count}", f"""
.globl _start
.type _start,@function
_start:
.cfi_startproc
    addi sp,sp,-16
.cfi_def_cfa_offset 16
    sd ra,8(sp)
.cfi_offset ra,-8
    call target
.rept {count}
    nop
.endr
    ld ra,8(sp)
.cfi_restore ra
    addi sp,sp,16
.cfi_def_cfa_offset 0
    ret
.cfi_endproc
.size _start,.-_start
""")
        for flag, width in [("--relax", 4), ("--no-relax", 8)]:
            inputs = [flag, frame, "--defsym=target=0x402100"]
            image, _ = reference(args.ref, f"advance-{count}{flag}", 243, inputs)
            [(length, _, program)] = read_frames(image).values()
            distance = width + count*2 + 2
            marker = bytes([2, distance]) if count else bytes([64+distance])
            require(marker+b"\xc1" in program and length == distance+8, "stale CFA advance")
    print("RISC-V frame length, advance_loc and advance_loc1 reflow passed")

    # A literal range has no ADD32/SUB32 pair to resize it.
    for alignment, size in [("", 10), (".p2align 3", 16)]:
        frame = assemble(args.clang, "riscv64", f"fixed-{size}", f"""
.globl _start
_start:
.Lfunc:
    call target
    {alignment}
    ret
.section .eh_frame,"a",@progbits
.p2align 3
.long 16,0
.byte 1,0x7a,0x52,0,1,0x78,1,1,0x1b,12,2,0
.long 16,24
.reloc ., R_RISCV_32_PCREL, .Lfunc
.long 0,{size},0
""")
        inputs = ["--relax", frame, "--defsym=target=0x402100"]
        if alignment:
            reject(args.ref, "ALIGN inside fixed frame range", *inputs)
        else:
            image, labels = reference(args.ref, "fixed-frame", 243, inputs)
            pc = labels["_start"]
            require(word(image, pc) & 127 == 0x17 and read_frames(image)[pc][0] == size,
                    "a fixed frame lost its AUIPC")
    print("RISC-V fixed ranges retained and conflicting ALIGN rejected")
