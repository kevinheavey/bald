"""Execute local-exec TLS with two independent thread blocks on Linux x86-64."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_reference_frame_audit import audit, without_sections
from link_reference import assemble, at, execute, named_sections, require, run, symbol_table
from link_reference_tools import check_failure, check_static, static_link, strict


# Walk the kernel's auxiliary vector. Copy only p_filesz to each fresh
# zeroed block at the same residue modulo p_align as p_vaddr. The TP
# follows the aligned end of that block, including any leading padding.
# A third call with the first TP checks that the two writes did not alias.
START = """
.globl _start
.text
_start:
    mov (%rsp),%rcx
    lea 16(%rsp,%rcx,8),%rsi
env:
    lodsq
    test %rax,%rax
    jne env
aux:
    lodsq
    mov %rax,%rdx
    lodsq
    cmp $3,%rdx
    cmove %rax,%rbx
    cmp $5,%rdx
    cmove %rax,%rcx
    test %rdx,%rdx
    jne aux
ph:
    cmpl $7,(%rbx)
    je tls
    add $56,%rbx
    loop ph
    ud2
tls:
    lea area(%rip),%rdi
    call install
    mov %rsi,%r12
    call test
    mov %eax,%r13d
    lea area+32768(%rip),%rdi
    call install
    call test
    cmp %r13d,%eax
    jne fail
    mov %r12,%rsi
    call set_fs
    call test
    sub %r13d,%eax
    cmp $1,%eax
    jne fail
    mov %r13d,%edi
    mov $60,%eax
    syscall
install:
    mov %rdi,%r8
    mov 16(%rbx),%rsi
    mov 48(%rbx),%r9
    dec %r9
    and %rsi,%r9
    add %r9,%rdi
    mov 32(%rbx),%rcx
    rep movsb
    mov 48(%rbx),%rcx
    mov 40(%rbx),%rsi
    add %r9,%rsi
    lea -1(%rcx,%rsi),%rsi
    neg %rcx
    and %rcx,%rsi
    add %r8,%rsi
    mov %rsi,(%rsi)
set_fs:
    mov $158,%eax
    mov $0x1002,%edi
    syscall
    test %eax,%eax
    jne fail
    ret
fail:
    ud2
.bss
.balign 8192
area: .skip 65536
"""


def compile_c(name, source):
    path = f"{name}.o"
    run("gcc", "-ffreestanding", "-fno-pic", "-O2", "-ftls-model=local-exec",
        "-c", "-x", "c", "-o", path, "-", source=source)
    return path


def tls_header(data, *, reference=True):
    offset = struct.unpack_from("<Q", data, 32)[0]
    count = struct.unpack_from("<H", data, 56)[0]
    headers = [offset + i*56 for i in range(count)]
    [pos] = [p for p in headers if struct.unpack_from("<I", data, p)[0] == 7]
    flags, start, va, pa, size, length, align = struct.unpack_from("<I6Q", data, pos+4)
    require(flags == 4 and va == pa and size <= length and align, "bad PT_TLS")
    if reference:
        require(va % align == start % align == 0, "unaligned reference TLS block")
    if size:
        # The file bytes must come from a PT_LOAD at va. LLD can
        # give that LOAD a smaller alignment than the per-thread copy.
        require(va % 4096 == start % 4096, "incongruent TLS load")
        require(at(data, va) == start and at(data, va+size-1) == start+size-1, "TLS mapping")
    return pos, start, size, length, align


def rows(data):
    offset, length, names = symbol_table(data)
    for p in range(offset, offset+length, 24):
        index, info, _, section, value, size = struct.unpack_from("<IBBHQQ", data, p)
        start = names+index
        yield data[start:data.index(0, start)].decode(), info % 16, section, value, size, p


def inspect(data, expected, *, reference=True):
    pos, start, size, length, align = tls_header(data, reference=reference)
    tls = {name: (section, value, count, p) for name, kind, section, value, count, p in rows(data)
           if kind == 6}
    require(set(tls) == set(expected), (tls, expected))
    shoff = struct.unpack_from("<Q", data, 40)[0]
    base = struct.unpack_from("<Q", data, pos+16)[0]
    if reference:
        ph, = struct.unpack_from("<Q", data, 32)
        count, = struct.unpack_from("<H", data, 56)
        loads = struct.iter_unpack("<II6Q", data[ph:ph+56*count])
        require((1, 6, start, base, base, size, length, max(align, 4096)) in loads,
                "incorrect TLS load")
    for name, (initial, alignment) in expected.items():
        section, value, count, _ = tls[name]
        typ, flags, address, file, extent = struct.unpack_from("<I4Q", data, shoff+section*64+4)
        require(flags & 0x403 == 0x403 and address <= base+value < address+extent, name)
        require(count == 4 and (base+value) % alignment == 0 and value+count <= length, name)
        if initial:
            require(typ == 1 and value+4 <= size and file == start+address-base, name)
            require(struct.unpack_from("<I", data, start+value)[0] == initial, name)
        else:
            require(typ == 8 and size <= value, name)
    require(align == max(a for _, a in expected.values()), (align, expected))
    return [pos, pos+4, pos+8, pos+16, pos+24, pos+32, pos+40, pos+48,
            *(p+8 for _, _, _, p in tls.values()), *([start] if size else [])]


def damage(ref, inputs, data, positions, *, check_audit=False):
    symbols, length, _ = symbol_table(data)
    header, _, size, _, _ = tls_header(data, reference=False)
    for pos in positions:
        damaged = bytearray(data)
        damaged[pos] ^= 1
        Path("changed").write_bytes(damaged)
        run(ref, "--check", "changed", *inputs, failure=check_failure(data, pos))
        # A pure .tbss has no file bytes. Its p_offset is immaterial
        # to the loader, although the deterministic producer fixes it.
        if check_audit and (size or pos != header+8):
            run(ref, "--audit", "changed", *inputs, failure="uncaught exception")
            if not symbols <= pos < symbols+length:
                Path("changed").write_bytes(without_sections(damaged))
                run(ref, "--audit-stripped", "changed", *inputs, failure="uncaught exception")


def trial(ref, bald, name, args, expected, result, *, reorder=False):
    out = Path(name)
    args = ["--eh-frame-hdr", *args]
    general = out.with_suffix(".general")
    run(*static_link(ref), "-o", general, *args)
    check_static(ref, general, *args)
    execute(general, result)
    # Its thread-local data shares a segment with other data.
    inspect(general.read_bytes(), expected, reference=False)
    audit(ref, general, args)
    strict(ref, out, *args)
    execute(out, result)
    data = out.read_bytes()
    repeat = out.with_suffix(".repeat")
    run(ref, "-o", repeat, *args)
    require(data == repeat.read_bytes(), "unstable TLS link")
    fields = inspect(data, expected)
    audit(ref, out, args)
    for _, kind, _, _, _, p in rows(data):
        if kind == 6:
            fields.extend([p+4, p+16])
    damage(ref, args, data, fields, check_audit=True)
    if name == "mixed":
        shoff, = struct.unpack_from("<Q", data, 40)
        for _, kind, section, _, _, _ in rows(data):
            if kind != 6:
                continue
            # A valid TLS symbol in a section with the opposite storage
            # type still gives the same numeric address.
            bad = bytearray(data)
            offset = shoff+section*64+4
            bad[offset] = 8 if bad[offset] == 1 else 1
            Path("changed").write_bytes(bad)
            run(ref, "--audit", "changed", *args, failure="misplaced")
    # Move the over-aligned initializer before its smaller peer. Both
    # module offsets and the TP-relative displacements can now differ.
    order = args[:-3] + args[-3:][::-1] if reorder else args
    tools = ["ld.bfd"] + ([bald] if bald else [])
    if shutil.which("ld.lld"):
        tools.append("ld.lld")
    for linker in tools:
        other = out.with_suffix("." + Path(linker).name)
        run(linker, "-static", "-o", other, *order)
        execute(other, result)
        inspect(other.read_bytes(), expected, reference=False)
        audit(ref, other, args)


def local_fields(ref, bald, start):
    obj = assemble("fields", """
        .text
        .globl test
        test:
          mov %fs:val@tpoff+4,%eax
          incl %fs:val@tpoff+4
          lea offsets(%rip),%rcx
          ret
        .data
        .globl offsets
        offsets:
          .quad val@tpoff-5
          .long val@tpoff+4
          .long val@size
        .section .tdata,"awT",@progbits
        .balign 16
        .type val,@tls_object
        val: .long 3,42
        .size val,.-val
    """)
    for linker in [ref, "ld.bfd"] + ([bald] if bald else []):
        out = Path("field-" + Path(linker).name)
        run(linker, "-o", out, start, obj)
        execute(out, 42)
        data = out.read_bytes()
        values = {name: v for name, _, _, v, _, _ in rows(data)}
        pos = at(data, values["offsets"])
        require(struct.unpack_from("<qiI", data, pos) == (-21, -12, 8), "TP addends or SIZE")
        audit(ref, out, [start, obj])
        if linker == ref:
            damage(ref, [start, obj], data, [pos, pos+8, at(data, values["test"])+4],
                   check_audit=True)


def pointer_initializer(ref, bald, start):
    # In the stripped image the only path to "target" goes through
    # the address in the initializer of "ptr".
    obj = assemble("pointer", """
        .text
        .globl test
        test:
          mov %fs:ptr@tpoff,%rdx
          mov %fs:count@tpoff,%eax
          add (%rdx),%eax
          incl %fs:count@tpoff
          ret
        .data
        target: .long 42
        .section .tdata,"awT",@progbits
        .balign 8
        ptr: .quad target
        .section .tbss,"awT",@nobits
        .balign 4
        count: .skip 4
    """)
    args = ["--gc-sections", start, obj]
    for linker in [ref, "ld.bfd"] + ([bald] if bald else []):
        out = Path("ptr-" + Path(linker).name)
        run(linker, "-o", out, *args)
        execute(out, 42)
        audit(ref, out, args)
        if linker == ref:
            data = out.read_bytes()
            _, off, _, _, _ = tls_header(data)
            target, = struct.unpack_from("<Q", data, off)
            damage(ref, args, data, [off, at(data, target)], check_audit=True)


def reject(ref, start, first, init):
    plain = compile_c("plain", "int x = 42;")
    wrong = compile_c("wrong", "extern int x; int test(void) { return x++; }")
    huge = assemble("huge", """
        .section .tbss,"awT",@nobits
        .globl x
        x: .skip 2147483649
    """)
    # The messages of the linker and of the freestanding stages.
    for inputs, *errors in [
        ([first, plain], "disagrees about whether x is thread-local", "inconsistent TLS"),
        ([wrong, init], "disagrees about whether x is thread-local", "inconsistent TLS"),
        ([first, huge], "out of range", "unrepresentable"),
    ]:
        for tool, error in zip((static_link(ref), (ref,)), errors):
            run(*tool, "-o", "bad", start, *inputs, failure=error)
            require(not Path("bad").exists(), "failed TLS link published a file")

    raw = Path(first).read_bytes()
    [rela] = named_sections(raw, ".rela.text")
    pos = struct.unpack_from("<Q", raw, rela+24)[0]
    # The linker takes relocations without a symbol, like the other linkers.
    for delta, value, *errors in [(8, 11, "disagrees about whether x is thread-local", "expected TLS relocation"),
                                  (8, 19, "does not mean what the command says", "unrecognized TLS instruction sequence"),
                                  (12, 0, None, "expected STT_TLS"),
                                  (0, 0xffff, "outside the section", "out-of-section TLS")]:
        bad = bytearray(raw)
        struct.pack_into("<I", bad, pos+delta, value)
        Path("broken.o").write_bytes(bad)
        for tool, error in zip((static_link(ref), (ref,)), errors):
            run(*tool, "-o", "bad", start, "broken.o", init, failure=error)
            require(Path("bad").exists() == (error is None), "malformed relocation published a file")
            Path("bad").unlink(missing_ok=True)


def sparse(ref, bald):
    # An alignment larger than the image base must not reserve file
    # padding for a module that consists entirely of NOBITS.
    obj = assemble("sparse", """
        .text
        .globl _start
        _start:
          mov $x@tpoff, %rax
          xor %edi, %edi
          cmp $-8388608, %rax
          setne %dil
          mov $60, %eax
          syscall
        .section .tbss,"awT",@nobits
        .p2align 23
        .globl x
        .type x,@tls_object
        x: .skip 4
        .size x,4
    """)
    trial(ref, bald, "sparse", [obj], {"x": (0, 2**23)}, 0)
    # The stages for all kinds of output align every segment to the variable, so their file is large.
    require(Path("sparse").stat().st_size < 32768, "NOBITS alignment consumed file space")


def larger_blocks(ref, bald):
    """The audit wants the smallest block. These working links have a larger one, so the
    statement about Bald's stages (`Tls.Audit.Serves`) asks for less."""
    use = assemble("use", """
        .globl _start
        .text
        _start:
          mov %fs:a@tpoff,%edi
          mov $60,%eax
          syscall
    """)
    # Only a note refers to b. GNU ld keeps b's section and LLD does not.
    keep = assemble("keep", """
        .section .tdata.used,"awT",@progbits
        .globl a
        a: .long 1
        .section .tdata.kept,"awT",@progbits
        .balign 64
        b: .long 2,3,4
        .section .note.keep,"",@note
        .quad b
    """)
    leave = assemble("leave", """
        .globl _start
        .text
        _start:
          mov $60,%eax
          xor %edi,%edi
          syscall
    """)
    # LLD writes a PT_TLS for a section without contents and GNU ld does not.
    empty, full = [assemble(name, f"""
        .section .tdata,"awT",@progbits
        .globl e
        e: {data}
    """) for name, data in [("empty", ""), ("full", ".long 7")]]
    linkers = [("bfd", "ld.bfd")]
    if shutil.which("ld.lld"):
        linkers.append(("lld", "ld.lld"))
    if bald:
        for flavor in ["bfd", "lld"]:
            path = Path("tools", f"ld.{flavor}")
            path.parent.mkdir(exist_ok=True)
            path.symlink_to(bald)
            linkers.append((flavor, path.absolute()))
    for number, (flavor, linker) in enumerate(linkers):
        for name, args, larger in [
            ("note", ["--gc-sections", use, keep], flavor == "bfd"),
            ("empty", [leave, empty], flavor == "lld"),
            ("full", [leave, full], False),
        ]:
            out = Path(f"{name}{number}")
            run(linker, "-static", "-o", out, *args)
            run(ref, "--audit", out, *args, failure="TLS template" if larger else None)


def fixtures(ref, bald):
    start = assemble("start", START)
    init = compile_c("init", "__thread int x = 42;")
    zero = compile_c("zero", "__thread int y __attribute__((aligned(32)));")
    first = compile_c("first", "extern __thread int x; int test(void) { return x++; }")
    second = compile_c("second", "extern __thread int y; int test(void) { return 42+y++; }")
    both = compile_c("both", "extern __thread int x,y; int test(void) { return x+y++; }")
    run("ar", "rcs", "vars.a", zero, init)
    run("ar", "rcsT", "vars-thin.a", zero, init)
    x = {"x": (42, 4)}
    y = {"y": (0, 32)}
    trial(ref, bald, "initialized", [start, first, init], x, 42)
    trial(ref, bald, "zeroed", [start, second, zero], y, 42)
    trial(ref, bald, "mixed", [start, both, zero, init], x | y, 42)
    trial(ref, bald, "archive", ["--gc-sections", start, both, "vars.a"], x | y, 42)
    trial(ref, bald, "thin", ["--gc-sections", start, both, "vars-thin.a"], x | y, 42)
    large = compile_c("large", "__thread int z __attribute__((aligned(4096))) = 9;")
    multi = compile_c("multi", "extern __thread int x,y,z; int test(void) { return x + y++ + z; }")
    trial(ref, bald, "multi", [start, multi, init, zero, large], x | y | {"z": (9, 4096)}, 51,
          reorder=True)
    wide = compile_c("wide", "__thread int x __attribute__((aligned(8192))) = 42;")
    tail = compile_c("tail", "__thread int y __attribute__((aligned(8192)));")
    trial(ref, bald, "wide", [start, first, wide], {"x": (42, 8192)}, 42)
    trial(ref, bald, "tail", [start, both, init, tail], x | {"y": (0, 8192)}, 42)
    trial(ref, bald, "gc", ["--gc-sections", start, first, zero, init], x, 42)
    sparse(ref, bald)
    from link_reference_script_tls import check_script_tls
    check_script_tls(ref, bald, start)
    local_fields(ref, bald, start)
    pointer_initializer(ref, bald, start)
    larger_blocks(ref, bald)
    reject(ref, start, first, init)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        fixtures(ref, bald)
    print("Lean TLS links, runtime checks and mutations passed")


if __name__ == "__main__":
    main()
