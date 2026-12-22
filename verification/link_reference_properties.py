"""GNU x86 properties from selected files, including compiler-generated notes."""

from pathlib import Path
import shutil
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, at, execute, named_sections, require, run

STACK_SIZE = 1
NO_COPY = 2
ABI_NEEDED = 0xb0008000
FEATURE = 0xc0000002
NEEDED = (0xc0008001, 0xc0008002)
USED = (0xc0010001, 0xc0010002)


def compile_object(compiler, name, protection, source):
    obj = f"{name}-{compiler}-{protection}.o"
    run(compiler, "-x", "c", "-Os", "-c", "-ffreestanding", "-fno-pie", "-fno-stack-protector",
        "-fno-asynchronous-unwind-tables", "-fno-unwind-tables", "-fcf-protection=" + protection,
        "-o", obj, "-", source=source)
    return obj


def program_rows(data, kind):
    start, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    return [p for p in range(start, start+56*count, 56) if struct.unpack_from("<I", data, p)[0] == kind]


def section(data):
    rows = list(named_sections(data, ".note.gnu.property"))
    require(len(rows) <= 1, "duplicate property section")
    return rows[0] if rows else None


def descriptor(code, value):
    if code == STACK_SIZE:
        return struct.pack("<IIQ", code, 8, value)
    if code == NO_COPY:
        return struct.pack("<II", code, 0)
    return struct.pack("<4I", code, 4, value, 0)


def inspect(path, rows):
    data = path.read_bytes()
    ph = program_rows(data, 0x6474e553)
    sh = section(data)
    if not rows:
        require(not ph and sh is None, (path, "spurious property"))
        return
    require(len(ph) == 1 and sh is not None, (path, "absent or duplicate property"))
    flags, off, addr, _, size, mem, align = struct.unpack_from("<I6Q", data, ph[0]+4)
    body = b"".join(descriptor(k, v) for k, v in rows)
    expected = struct.pack("<III4s", 4, len(body), 5, b"GNU\0") + body
    require((flags, size, mem, align) == (4, len(expected), len(expected), 8), path)
    require(at(data, addr) == off and addr % 8 == 0 and off % 8 == 0, path)
    require(data[off:off+size] == expected, (path, data[off:off+size], expected))
    require(struct.unpack_from("<IQQQQIIQQ", data, sh+4) ==
            (7, 2, addr, off, size, 0, 0, 8, 0), path)
    require(any(data[p+4:p+56] == data[ph[0]+4:ph[0]+56] for p in program_rows(data, 4)), path)


def annotated(name, body, rows):
    entries = []
    for k, value in rows:
        if k == STACK_SIZE:
            entries.append(f".long {k},8\n.quad {value}")
        elif k == NO_COPY:
            entries.append(f".long {k},0")
        else:
            entries.append(f".long {k},4,{value},0")
    entries = "\n".join(entries)
    return assemble(name, f"""
        {body}
        .section .note.gnu.property,"a",@note
        .balign 8
        .long 4,2f-1f,5
        .asciz "GNU"
        1:
        {entries}
        2:
    """)


def repeated(name, body, notes):
    """One section holding several complete notes, as glibc assembles them."""
    joined = []
    for rows in notes:
        data = b"".join(descriptor(k, v) for k, v in rows)
        words = struct.pack("<III4s", 4, len(data), 5, b"GNU\0") + data
        joined.append(".byte " + ",".join(map(str, words)))
    return assemble(name, f"""
        {body}
        .section .note.gnu.property,"a",@note
        .balign 8
        {chr(10).join(joined)}
    """)


def concatenated(ref, producers):
    # A file unites the words of its own notes, even FEATURE_1_AND.
    # The last stack size wins. Files are then merged as usual.
    body = ".global _start\n_start: mov $60,%eax; mov $42,%edi; syscall"
    first, isa = NEEDED[1], USED[1]
    split = repeated("split", body, [[(FEATURE, 1)], [(FEATURE, 2)]])
    zero = repeated("split-zero", body, [[(FEATURE, 3)], [(FEATURE, 0)]])
    caller = repeated("split-call", body.replace("_start:", "_start: call other;"),
                      [[(FEATURE, 1)], [(FEATURE, 2)]])
    half = annotated("half", ".global other\nother: ret", [(FEATURE, 2)])
    for name, inputs, bits in [("split", [split], 3), ("zero", [zero], 3), ("half", [caller, half], 2)]:
        for _, path in images(ref, producers, "notes-"+name, inputs, 42):
            inspect(path, [(FEATURE, bits)])
            stripped(ref, path, inputs)
    full = repeated("many", body, [
        [(STACK_SIZE, 65536), (FEATURE, 1), (first, 1), (isa, 1)],
        [(STACK_SIZE, 4096), (NO_COPY, 0)],
        [(FEATURE, 2), (first, 2), (isa, 4)]])
    for _, path in images(ref, ["ld.bfd"], "notes-many", [full], 42):
        inspect(path, [(STACK_SIZE, 4096), (NO_COPY, 0), (FEATURE, 3), (first, 3), (isa, 5)])
        stripped(ref, path, [full])

    # Every note is checked, and their sizes must cover the section.
    data = Path(split).read_bytes()
    off, = struct.unpack_from("<Q", data, section(data)+24)
    for field in [4, 32, 36, 40, 44, 52, 60]:
        change = bytearray(data)
        change[off+field] ^= 1
        Path("broken-second.o").write_bytes(change)
        run(ref, "-o", "bad-second", "broken-second.o", failure="property")
    require(not Path("bad-second").exists(), "malformed second note left an executable")


def damaged(ref, path, inputs):
    data = bytearray(path.read_bytes())
    ph, = program_rows(data, 0x6474e553)
    nh, = program_rows(data, 4)
    off, = struct.unpack_from("<Q", data, ph+8)
    bad = Path("corrupt-properties")
    for field, reason in [(ph, "missing or duplicate"), (ph+4, "mapping"), (ph+8, "mapping"),
                          (ph+16, "mapping"), (ph+32, "mapping"), (ph+40, "mapping"),
                          (ph+48, "mapping"), (nh, "mapping"), (nh+4, "mapping"),
                          (off+24, "mismatch"), (off+28, "entry")]:
        change = data.copy()
        change[field] ^= 1
        bad.write_bytes(change)
        run(ref, "--check", bad, *inputs, failure="image does not satisfy")
        for mode in ("--audit", "--audit-stripped"):
            run(ref, mode, bad, *inputs, failure=reason)
    # A second note with the same descriptor but a different mapping
    # must not escape the uniqueness check on the covering PT_NOTE.
    stack, = program_rows(data, 0x6474e551)
    change = data.copy()
    change[stack:stack+56] = data[nh:nh+56]
    change[stack+16] ^= 8
    bad.write_bytes(change)
    for mode in ("--audit", "--audit-stripped"):
        run(ref, mode, bad, *inputs, failure="mapping")
    for field in [4, 8, 16, 24, 32, 48]:
        change = data.copy()
        change[section(data)+field] ^= 1
        bad.write_bytes(change)
        run(ref, "--audit", bad, *inputs, failure="property section")
        run(ref, "--audit-stripped", bad, *inputs)


def malformed(ref, obj):
    data = bytearray(Path(obj).read_bytes())
    sh = section(data)
    off, = struct.unpack_from("<Q", data, sh+24)
    wrong = Path("broken-property.o")
    for field in [sh+8, sh+48, off, off+4, off+8, off+12, off+20, off+28]:
        change = data.copy()
        change[field] ^= 1
        wrong.write_bytes(change)
        run(ref, "-o", "bad-note", wrong, failure="property")
    for code in [FEATURE, FEATURE-1, 0xc0010003]:
        change = data.copy()
        struct.pack_into("<I", change, off+32, code)
        wrong.write_bytes(change)
        run(ref, "-o", "bad-note", wrong, failure="property entry")
    require(not Path("bad-note").exists(), "malformed note left an executable")


def placement(ref, inputs, expected):
    # The internal object for LONG must be neutral in the intersection.
    # Header bytes include the two new program entries and exclude the note.
    script = Path("property.ld")
    script.write_text("""SECTIONS {
        .text 0x410000 : { *(.text*) }
        .data 0x420000 : { LONG(SIZEOF_HEADERS) }
    }""")
    for i, options in enumerate([["--runtime"], ["-T", script], ["--runtime", "-T", script]]):
        path = Path(f"property-plan-{i}")
        args = [*options, *inputs]
        run(ref, "-o", path, *args)
        run(ref, "--check", path, *args)
        execute(path, 42)
        inspect(path, expected)
        if "-T" in options:
            data = path.read_bytes()
            count, = struct.unpack_from("<H", data, 56)
            value, = struct.unpack_from("<I", data, at(data, 0x420000))
            require(value == 64 + count*56, (count, value))
        run(ref, "--audit", path, *args)
        stripped(ref, path, args)

    # A second PT_NOTE with an unrelated owner/type does not cover the
    # property. Select the correct range even with a build ID present.
    run("ld.bfd", "-static", "--build-id=sha1", "-o", "identified", *inputs)
    run(ref, "--audit", "identified", *inputs)
    stripped(ref, "identified", inputs)


def generic_properties(ref):
    # GNU ld keeps ABI properties and older ISA encodings. LLD and
    # Bald drop those notes in these static images.
    body = ".global _start\n_start: mov $60,%eax; mov $42,%edi; syscall"
    large = (1 << 36) + 8192
    rows = [(STACK_SIZE, large), (NO_COPY, 0), (ABI_NEEDED, 1)]
    first = annotated("limits", body, rows)
    other = annotated("smaller", ".global requested\nrequested: ret", [(STACK_SIZE, 65536)])
    empty = annotated("zero-limit", body, [(STACK_SIZE, 0)])
    marker = annotated("marker-only", body, [(NO_COPY, 0)])
    plain = assemble("plain-limit", body)
    caller = assemble("call-limit", body.replace("_start:", "_start: call requested;"))
    run("ar", "rcsT", "limits.a", other)
    for name, inputs, expected in [
        ("zero", [empty], [(STACK_SIZE, 0)]),
        ("no-copy", [marker], [(NO_COPY, 0)]),
        ("max", ["--gc-sections", first, other], rows),
        ("reverse", ["--gc-sections", other, first], rows),
        ("dormant", [plain, "limits.a"], []),
        ("selected", ["--gc-sections", caller, "limits.a"], [(STACK_SIZE, 65536)]),
    ]:
        for tool, path in images(ref, ["ld.bfd"], "generic-"+name, inputs, 42):
            inspect(path, expected)
            stripped(ref, path, inputs)
            if tool == ref and name == "max":
                original = path.read_bytes()
                pos, = struct.unpack_from("<Q", original, section(original)+24)
                # The upper half of STACK_SIZE is data. NO_COPY has no
                # value, so the next property starts eight bytes later.
                for offset, reason in [(28, "mismatch"), (36, "entry"), (48, "mismatch")]:
                    data = bytearray(original)
                    data[pos+offset] ^= 1
                    Path("bad-generic-property").write_bytes(data)
                    for mode in ("--audit", "--audit-stripped"):
                        run(ref, mode, "bad-generic-property", *inputs, failure=reason)

    # The two older x86 ISA families use different type numbers but
    # the same USED and NEEDED rules.
    used = (0xc0000000, 0xc0010000)
    needed = (0xc0000001, 0xc0008000)
    keys = sorted(used + needed)
    left = annotated("legacy-isa", body, [(k, 1) for k in keys])
    right = annotated("legacy-more", ".global isa2\nisa2: ret", [(k, 2) for k in keys])
    for name, inputs, expected in [
        ("either", ["--gc-sections", left, right], [(k, 3) for k in keys]),
        ("missing", ["--gc-sections", left, other], [(STACK_SIZE, 65536)] + [(k, 1) for k in needed]),
    ]:
        for _, path in images(ref, ["ld.bfd"], "compat-isa-"+name, inputs, 42):
            inspect(path, expected)
            stripped(ref, path, inputs)

    wrong = Path("invalid-size.o")
    for obj, width in [(marker, 4), (empty, 0), (first, 4)]:
        data = bytearray(Path(obj).read_bytes())
        pos, = struct.unpack_from("<Q", data, section(data)+24)
        struct.pack_into("<I", data, pos+20, width)
        wrong.write_bytes(data)
        run(ref, "-o", "wrong-size", wrong, failure="property entry")
    require(not Path("wrong-size").exists(), "bad property length left an output")


def check_properties(ref, producers):
    generic_properties(ref)
    concatenated(ref, producers)
    start = """
        extern int answer(void);
        void _start(void) {
            __asm__ volatile ("syscall" : : "a"(60), "D"(answer()) : "rcx", "r11", "memory");
        }
    """
    answer = "int answer(void) { return 42; }"
    unprotected = assemble("dormant", ".global unused\nunused: ret")
    for compiler in ["gcc"] + (["clang"] if shutil.which("clang") else []):
        entry = compile_object(compiler, "protected", "full", start)
        for mode, bits in [("full", 3), ("branch", 1), ("return", 2), ("none", 0)]:
            obj = compile_object(compiler, "answer", mode, answer)
            inputs = [entry, obj]
            case = f"properties-{compiler}-{mode}"
            for tool, path in images(ref, producers, case, inputs, 42):
                inspect(path, [(FEATURE, bits)] if bits else [])
                stripped(ref, path, inputs)
                if tool == ref and compiler == "gcc" and mode == "full":
                    damaged(ref, path, inputs)
                    placement(ref, inputs, [(FEATURE, 3)])
            if mode == "branch":
                archive = f"properties-{compiler}.a"
                run("ar", "rcsT", archive, unprotected, obj)
                inputs = ["--gc-sections", entry, archive]
                for _, path in images(ref, producers, case+"-lazy", inputs, 42):
                    inspect(path, [(FEATURE, 1)])
                    stripped(ref, path, inputs)
                # The unprotected object's code is dead, but its property
                # still participates if it is included as a regular object.
                for _, path in images(ref, producers, case+"-dead", [*inputs, unprotected], 42):
                    inspect(path, [])

    # GNU ld preserves ISA and FEATURE_2 words. Some producers currently
    # discard these, so compare their contents against GNU ld only.
    body = ".global _start\n_start: mov $60,%eax; mov $42,%edi; syscall"
    first = [(FEATURE, 3)] + [(k, 1) for k in NEEDED + USED]
    second = [(FEATURE, 2)] + [(k, 2) for k in NEEDED + USED]
    entry = annotated("multiple", body, first)
    extra = annotated("more", ".global marker\nmarker: ret", second)
    for name, inputs, expected in [
        ("all", [entry], first),
        ("both", [entry, extra], [(FEATURE, 2)] + [(k, 3) for k in NEEDED + USED]),
        ("one", [entry, unprotected], [(k, 1) for k in NEEDED]),
    ]:
        for _, path in images(ref, ["ld.bfd"], "isa-"+name, inputs, 42):
            inspect(path, expected)
    malformed(ref, entry)
    print("Static GNU property merging, archive selection and note audits passed")
