"""Audit small freestanding programs from Bald and LLD, and damaged copies of them.

Each damaged file differs from a working program in one decision of the
linker. The named audit must reject it for what is wrong in the output, which
is not the same as failing to understand the file.
"""

from pathlib import Path
import shutil
import struct

from link_arch_audit import symbol_row
from link_arch_tools import execute, signed, word
from link_reference_tools import at, named_sections, require, run, symbol_table_header, symbols

# The audit's reasons for finding fault with an output, as opposed to being unable to read it.
FIELDS = "observed bytes or load map do not implement target relocations"
ENTRY = "wrong entry point"
BRANCH = "AArch64 branch reaches neither its target nor a veneer"
VENEER = "invalid AArch64 veneer"
SYMBOL = "binding, size or address mismatch"

COMPILE = ["-O2", "-ffreestanding", "-fno-unwind-tables", "-fno-asynchronous-unwind-tables",
           "-fno-stack-protector", "-c", "-x", "c"]
TARGETS = {"aarch64": ["-m", "aarch64linux"], "riscv64": ["-m", "elf64lriscv"]}
STACK, PROPERTY, ATTRIBUTES = 0x6474e551, 0x6474e553, 0x70000003
NO_STACK = '\n.section .note.GNU-stack,"",%progbits\n'

VALUES = """
const unsigned table[2] = {%d,%d};
unsigned delta = %d;
const unsigned *ptr = &table[0];
unsigned calc(const unsigned *p) { return *p; }
unsigned other(const unsigned *p) { return *p + 1; }
"""
EXTERNS = """
extern const unsigned table[2];
extern unsigned delta;
extern unsigned calc(const unsigned *);
"""


def field(image, offset, form="I"):
    return struct.unpack_from("<" + form, image, offset)[0]


def put(image, offset, value, form="I"):
    data = bytearray(image)
    struct.pack_into("<" + form, data, offset, value)
    return bytes(data)


def flip(image, offset, mask):
    return put(image, offset, field(image, offset) ^ mask)


def headers(image, kind):
    """File offsets of the program headers of one kind."""
    first = field(image, 32, "Q")
    return [p for p in range(first, first + 56*field(image, 56, "H"), 56) if field(image, p) == kind]


def fixups(obj):
    """The offset of the first relocation of each type in an object file."""
    data = Path(obj).read_bytes()
    _, sections = symbol_table_header(data)
    rows = {}
    for s in sections:
        if field(data, s+4) == 4:
            start, size = struct.unpack_from("<QQ", data, s+24)
            for p in range(start, start+size, 24):
                rows.setdefault(field(data, p+8), field(data, p, "Q"))
    return rows


def compiler(args, target, *flags):
    def build(name, source, *extra, language="c"):
        options = [language if x == "c" else x for x in COMPILE]
        run(args.clang, f"--target={target}-linux-gnu", *flags, *options, *extra, "-o", name + ".o", "-", source=source)
        return name + ".o"
    return build


def producers(args):
    return [(name, tool) for name, tool in [("ref", args.ref), ("bald", args.bald), ("lld", args.lld)] if tool]


def link(args, target, name, tool, inputs, expected=42):
    """Link, audit and run one program."""
    path = Path(f"program.{name}")
    path.unlink(missing_ok=True)
    flags = [] if name == "ref" else [*TARGETS[target], "-static", "--build-id=none"]
    run(tool, *flags, "-o", path, *inputs)
    qemu = shutil.which("qemu-" + target)
    if qemu:
        execute(qemu, path, expected)
    return path.read_bytes(), {k: v[0] for k, v in symbols(path).items()}


def accept(args, image, inputs):
    Path("candidate").write_bytes(image)
    run(args.ref, "--audit", "candidate", *inputs)


def reject(args, image, inputs, reason=FIELDS):
    Path("damaged").write_bytes(image)
    run(args.ref, "--audit", "damaged", *inputs, failure=reason)


def reject_all(args, image, inputs, names):
    """Damage that does not depend on the machine."""
    reject(args, put(image, 24, names["other"], "Q"), inputs, ENTRY)
    for pos, value in [(4, 1), (5, 2)]:                     # 32-bit, big-endian
        reject(args, put(image, pos, value, "B"), inputs, "uncaught exception")
    reject(args, put(image, at(image, names["ptr"]), names["table"] + 4, "Q"), inputs)
    reject(args, flip(image, at(image, names["delta"]), 1), inputs)
    reject(args, put(image, headers(image, STACK)[0] + 4, 7), inputs)
    # A file cut short anywhere must not pass for the whole one.
    for cut in range(8):
        Path("damaged").write_bytes(image[:len(image) * cut // 8])
        run(args.ref, "--audit", "damaged", *inputs, failure="uncaught exception")
        broken = Path("cut.o")
        first = next(x for x in inputs if x.endswith(".o"))
        whole = Path(first).read_bytes()
        broken.write_bytes(whole[:len(whole) * cut // 8])
        reject(args, image, [str(broken) if x == first else x for x in inputs], "uncaught exception")


ARM_START = """
.globl _start
.type _start,%function
_start:
#ifdef PROFILE_BTI
  hint #34
#endif
  bl choose
  mov x8,#93
  svc #0
.size _start,.-_start
.globl choose
.type choose,%function
choose:
#ifdef PROFILE_BTI
  hint #34
#endif
  b compute
.size choose,.-choose
#if PROFILE_BTI
.section .note.gnu.property,"a",%note
.p2align 3
.word 4,16,5
.asciz "GNU"
.word 0xc0000000,4,PROFILE_BTI,0
#endif
""" + NO_STACK


def arm_branch(pc, target):
    return 0x94000000 | ((target - pc) // 4 & 0x3ffffff)


def separate_pages(image, size):
    """Loads with different permissions must not meet in a page of this size."""
    rows = [struct.unpack_from("<IIQQQQQQ", image, p) for p in headers(image, 1)]
    for a, b in zip(rows, rows[1:]):
        require((a[3] + a[6] - 1) // size < b[3] // size, "loads share a large page")


def arm_calls(args):
    """Calls, page pairs, pointers and branch protection.

    The note asks the kernel to enforce landing pads in the whole program, so
    a feature has to be in every input.
    """
    build = compiler(args, "aarch64", "-fno-pic")
    values = VALUES % (23, 35, 7)
    work = EXTERNS + "unsigned compute(void) { return calc(&table[1]) + delta; }"
    # BTI is bit 0, PAC bit 1 and GCS bit 2.
    for protect, declared, expected in [(False, 0, None), (True, 0, None), (True, 1, 1), (True, 7, 3), (True, 2, 2)]:
        flags = ["-mbranch-protection=bti+pac-ret"] if protect else []
        inputs = [build("start", ARM_START, f"-DPROFILE_BTI={declared}", language="assembler-with-cpp"),
                  build("work", work, *flags), build("values", values, *flags)]
        rows = fixups("work.o")
        call, low, load = rows[283], rows[277], rows[285]
        for name, tool in producers(args):
            image, names = link(args, "aarch64", name, tool, inputs)
            accept(args, image, inputs)
            if name != "ref":
                separate_pages(image, 65536)
            reject_all(args, image, inputs, names)
            pc = names["compute"] + call
            reject(args, put(image, at(image, pc), arm_branch(pc, names["other"])), inputs, BRANCH)
            code = at(image, names["compute"])
            for offset, bit in [(low-4, 29), (low, 12), (low, 5), (load, 10), (call, 31)]:
                reject(args, flip(image, code + offset, 1 << bit), inputs)

            notes = headers(image, PROPERTY)
            require(len(notes) == (expected is not None), (name, declared, "property segment"))
            if expected is None:
                continue
            [header] = notes
            note = field(image, header+8, "Q")
            require(field(image, note+24) == expected, "feature intersection")
            reject(args, put(image, note+24, expected ^ 1), inputs, "GNU property mismatch")
            reject(args, put(image, note+24, expected | 4), inputs, "GNU property mismatch")
            reject(args, put(image, header+32, 16, "Q"), inputs, "invalid GNU property mapping")
            reject(args, put(image, header, 0), inputs, "missing or duplicate GNU property segment")
            # Without the declaration in one input, the output must not have it either.
            plain = [build("plain", ARM_START, "-DPROFILE_BTI=0", language="assembler-with-cpp"), *inputs[1:]]
            reject(args, image, plain, "unexpected GNU property note")


def arm_veneers(args):
    """Three calls share two veneers, in both directions."""
    build = compiler(args, "aarch64")
    inputs = [build("calls", """
.globl _start
.type _start,%function
_start:
  bl alt
  bl alt
  bl far
  mov x8,#93
  svc #0
.size _start,.-_start
.section .rodata,"a",%progbits
.byte 7
""" + NO_STACK, language="assembler"), build("far", """
.section .fini,"ax",%progbits
.p2align 2
.globl far
.type far,%function
far:
  mov w0,#42
  ret
.size far,.-far
.globl alt
.type alt,%function
alt:
  mov w0,#70
  ret
.size alt,.-alt
""" + NO_STACK, language="assembler")]
    for text, fini in [(0x410000, 0x10000000), (0x10000000, 0x410000)]:
        # The load between them keeps the file small.
        places = sorted([(text, ".text"), (0x5000000, ".rodata"), (fini, ".fini")])
        script = Path("far.ld")
        script.write_text("SECTIONS {\n%s}\n" % "".join(f". = {a:#x}; {n} : {{ *({n}) }}\n" for a, n in places))
        starts = [f"--section-start=.text={text:#x}", "--section-start=.rodata=0x5000000", f"--section-start=.fini={fini:#x}"]
        for name, tool in producers(args):
            if name == "ref":
                continue
            image, names = link(args, "aarch64", name, tool, [*starts, *inputs])
            accept(args, image, inputs)
            require(names["_start"] == text and names["far"] == fini, "section starts")
            # A placement script states the same addresses as the options.
            accept(args, image, ["-T", script, *inputs])
            Path("near.ld").write_text(script.read_text().replace(f"{fini:#x}", f"{fini + 0x10000:#x}"))
            reject(args, image, ["-T", "near.ld", *inputs])

            def goto(pc):
                return pc + 4*signed(word(image, pc) & 0x3ffffff, 26)

            alt, far = goto(text), goto(text + 8)
            require(goto(text + 4) == alt != far, "shared veneers")
            for via, target in [(alt, "alt"), (far, "far")]:
                require(struct.unpack_from("<IIQ", image, at(image, via)) ==
                        (0x58000050, 0xd61f0200, names[target]), "absolute veneer")
            # A working veneer to the wrong function, a veneer that loads
            # the wrong function, and one that clobbers the link register.
            code = at(image, text)
            reject(args, put(image, code+8, arm_branch(text+8, alt)), inputs, VENEER)
            reject(args, put(image, at(image, far)+8, names["alt"], "Q"), inputs, VENEER)
            reject(args, put(image, at(image, far)+4, 0xd63f0200), inputs, BRANCH)

            # Exchange the veneers. The file is wrong until all calls follow.
            swapped = put(put(image, at(image, far)+8, names["alt"], "Q"), at(image, alt)+8, names["far"], "Q")
            for name_, value in [(b"__AArch64AbsLongThunk_far", alt), (b"__AArch64AbsLongThunk_alt", far)]:
                swapped = put(swapped, symbol_row(image, name_)+8, value, "Q")
            for offset, via in [(0, far), (4, far), (8, alt)]:
                reject(args, swapped, inputs, VENEER)
                swapped = put(swapped, code+offset, arm_branch(text+offset, via))
            accept(args, swapped, inputs)
            Path("swapped").write_bytes(swapped)
            Path("swapped").chmod(0o755)
            qemu = shutil.which("qemu-aarch64")
            if qemu:
                execute(qemu, "swapped", 42)


def arm_addresses(args):
    """ADRP and ADD become ADR when the target is close enough."""
    build = compiler(args, "aarch64", "-fno-pic")
    inputs = [build("start", ARM_START, language="assembler-with-cpp"),
              build("address", EXTERNS + "unsigned compute(void) { return calc(table) + delta + 12; }"),
              build("values", VALUES % (23, 35, 7))]
    low = fixups("address.o")[277]
    for name, tool in producers(args):
        fixed = ["--no-relax", *inputs]
        plain, _ = link(args, "aarch64", name, tool, fixed)
        accept(args, plain, fixed)
        accept(args, plain, inputs)
        image, names = link(args, "aarch64", name, tool, inputs)
        accept(args, image, inputs)
        pc = names["compute"] + low
        insn = word(image, pc)
        if insn & 0x9f000000 != 0x10000000:
            require(name == "ref", (name, "did not relax ADRP"))
            continue
        reject(args, image, fixed)
        # A valid ADR to another object, another register, and one word that has lost its pair.
        delta = names["delta"] - pc
        wrong = 0x10000000 | (delta & 3) << 29 | (delta & 0x1ffffc) << 3 | insn & 31
        for place, value in [(pc, wrong), (pc, insn ^ 1), (pc-4, word(plain, pc-4))]:
            require(value != word(image, place), "undamaged")
            reject(args, put(image, at(image, place), value), inputs)


def arm_got(args):
    """Static PIC reads its addresses from the GOT, or forms them itself."""
    start = compiler(args, "aarch64", "-fno-pic")
    build = compiler(args, "aarch64", "-fPIC")
    ends = [start("start", ARM_START, language="assembler-with-cpp"), start("values", VALUES % (23, 35, 7))]
    for body, count in [("table[1] + delta", 2), ("delta + 35", 1)]:
        inputs = [ends[0], build("got", EXTERNS + "unsigned compute(void) { return %s; }" % body), ends[1]]
        for name, tool in producers(args):
            plain, _ = link(args, "aarch64", name, tool, ["--no-relax", *inputs])
            [got] = named_sections(plain, ".got")
            slots, size = struct.unpack_from("<QQ", plain, got+24)
            require(size == 8*count, "GOT size")
            for options in [["--no-relax"], []]:
                accept(args, plain, [*options, *inputs])
                first = field(plain, slots, "Q")
                if count == 2:
                    # Both slots still point to live data. The code decides which is which.
                    second = field(plain, slots+8, "Q")
                    reject(args, put(put(plain, slots, second, "Q"), slots+8, first, "Q"), [*options, *inputs])
                    reject(args, put(plain, slots+8, first, "Q"), [*options, *inputs])
                reject(args, put(plain, slots, 0, "Q"), [*options, *inputs])
            if count == 2:
                continue
            far = [] if name == "ref" else [["--section-start=.text=0x210000", "--section-start=.data=0x600000"]]
            for starts in [[], *far]:
                image, names = link(args, "aarch64", name, tool, [*starts, *inputs])
                accept(args, image, inputs)
                code = at(image, names["compute"])
                if name != "ref":
                    require((field(image, code) == 0xd503201f) == (not starts), "ADR in range only")
                    # The code never reads the table, so nothing locates it.
                    reject(args, image, ["--no-relax", *inputs], "uncaught exception")
                reject(args, flip(image, code+4, 1), inputs)


RV_START = """
.globl _start
.type _start,@function
_start:
#ifdef __riscv_compressed
  li a0,0
  bnez a0,.Lskip
#endif
  call choose
#ifdef __riscv_compressed
  j .Lexit
.Lskip:
  li a0,1
.Lexit:
#endif
  li a7,93
  ecall
.size _start,.-_start
.p2align 4
.globl choose
.type choose,@function
choose:
  bne zero,zero,_start
  tail compute
.size choose,.-choose
""" + NO_STACK
RV_BRANCHES = """
.globl _start
.type _start,@function
_start:
  bne zero,zero,.Ldone
.Lbefore:
  call compute
.Ldone:
  bltu zero,zero,.Lbefore
  .reloc ., R_RISCV_BRANCH, _start
  bne zero,zero,0
  j .Lexit
  li a0,1
.Lexit:
  li a7,93
  ecall
.size _start,.-_start
""" + NO_STACK
RV_WORK = EXTERNS + "unsigned compute(void) { unsigned n = calc(&table[1]) + delta; delta = n; return n; }"
RV_VALUES = VALUES % (17, 26, 16)
RV_FLAGS = ["-mabi=lp64", "-msmall-data-limit=0", "-mcmodel=medany", "-fno-pic"]


def riscv(args):
    """Shortened calls, alignment, HI20/LO12 pairs and compressed code."""
    for compressed, branches in [(False, False), (True, False), (False, True)]:
        build = compiler(args, "riscv64", "-march=rv64imc" if compressed else "-march=rv64im", *RV_FLAGS)
        objects = [build("start", RV_BRANCHES if branches else RV_START, language="assembler-with-cpp"),
                   build("work", RV_WORK), build("values", RV_VALUES)]
        rows = fixups("work.o")
        for relax in [True, False]:
            inputs = ["--relax" if relax else "--no-relax", *objects]
            for name, tool in producers(args):
                image, names = link(args, "riscv64", name, tool, inputs)
                accept(args, image, inputs)
                if relax:
                    reject(args, image, ["--no-relax", *objects], "uncaught exception")
                if branches:
                    start, back = at(image, names["_start"]), 8 if relax else 12
                    for offset, bit in [(0, 9), (0, 15), (back, 9), (back+4, 9), (back+8, 22)]:
                        reject(args, flip(image, start + offset, 1 << bit), inputs)
                    continue
                reject_all(args, image, inputs, names)
                riscv_damage(args, image, inputs, names, rows, relax)
                if compressed:
                    riscv_compressed(args, image, inputs, names, relax)


def riscv_damage(args, image, inputs, names, rows, relax):
    [section] = named_sections(image, ".riscv.attributes")
    reject(args, put(image, field(image, section+24, "Q") + 17, 8, "B"), inputs, "inconsistent RISC-V attributes")
    reject(args, put(image, headers(image, ATTRIBUTES)[0] + 4, 6), inputs, "invalid RISC-V attributes program header")
    size = symbol_row(image, b"compute") + 16
    reject(args, put(image, size, field(image, size, "Q") + 4, "Q"), inputs, SYMBOL)

    # Call another live function. Then give that one the expected name too.
    code = at(image, names["compute"])
    call = code + rows[19]
    delta = names["other"] - names["compute"] - rows[19]
    require(0 < delta < 1024, "distance to the other function")
    if relax:
        wrong = (call, delta << 20 | 0xef)
        reject(args, flip(image, call, 0x80), inputs)       # link register
        end = at(image, names["_start"]) + field(image, symbol_row(image, b"_start") + 16, "Q")
        reject(args, put(image, end, 0x00100013), inputs, "invalid relocated ALIGN padding")
    else:
        wrong = (call+4, delta << 20 | field(image, call+4) & 0xfffff)
    reject(args, put(image, *wrong), inputs)
    calc, other = symbol_row(image, b"calc"), symbol_row(image, b"other")
    swapped = bytearray(image)
    swapped[calc:calc+24], swapped[other:other+24] = image[other:other+24], image[calc:calc+24]
    accept(args, swapped, inputs)                           # only the order of the table
    for row in [calc, other]:
        swapped[row:row+4] = image[row:row+4]
    reject(args, put(swapped, *wrong), inputs, SYMBOL)

    store = code + rows[25] - (4 if relax else 0)
    for place, bit in [(code + rows[23], 12), (code + rows[24], 20), (store, 7), (store, 15)]:
        reject(args, flip(image, place, 1 << bit), inputs)


def riscv_compressed(args, image, inputs, names, relax):
    start = at(image, names["_start"])
    reject(args, put(image, 48, 0, "B"), inputs)
    reject(args, put(image, start+2, image[start+2] ^ 0x80, "B"), inputs)
    # Branches to the offsets they would have with the other call lengths.
    reject(args, put(image, start+2, 0xe511 if relax else 0xe501, "H"), inputs)
    reject(args, put(image, start + (8 if relax else 12), 0xa009, "H"), inputs)
    if relax:
        reject(args, put(image, at(image, names["choose"])+8, 0xa011, "H"), inputs)
        reject(args, put(image, start+4, 0xa001, "H"), inputs, SYMBOL)      # C.J leaves no return address


def programs(args):
    arm_calls(args)
    arm_veneers(args)
    arm_addresses(args)
    arm_got(args)
    riscv(args)
    print("Freestanding AArch64 and RV64 programs from each linker and their damaged copies passed")
