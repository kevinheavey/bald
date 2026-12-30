"""Read-only data in the load of the code, with `-z noseparate-code` of GNU ld and `--no-rosegment` of LLD."""

from pathlib import Path
import struct

from link_reference_tools import assemble, execute, require, run, symbols

# Constants, unwind data, a property and data that the program can write.
SOURCE = """
    .text
    .globl _start
    _start: .cfi_startproc
            mov constant(%rip),%edi
            add variable(%rip),%edi
            mov $60,%eax
            syscall
            .cfi_endproc
    .section .rodata,"a"
    .balign 4
    .globl constant
    constant: .long 40
    .data
    .balign 4
    .globl variable
    variable: .long 2
    .section .note.gnu.property,"a",@note
    .balign 8
    .long 4, 16, 5
    .asciz "GNU"
    .long 0xc0000002, 4, 3, 0
"""


def loads(data):
    """The position, flags, address and size of each load."""
    table, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    for pos in range(table, table+56*count, 56):
        kind, flags, _, address, _, _, size = struct.unpack_from("<IIQQQQQ", data, pos)
        if kind == 1:
            yield pos, flags, address, size


def home(data, address):
    [row] = [(pos, flags) for pos, flags, base, size in loads(data) if base <= address < base+size]
    return row


def check_shared_code(ref, bald=None):
    """A load can have the permission of code beside that of its data, but only if an option asks for that, and no other permission."""
    main = assemble("shared-code", SOURCE)
    bare = assemble("shared-bare", SOURCE.replace(".cfi_startproc", "").replace(".cfi_endproc", ""))
    gnu, lld = ["-z", "noseparate-code"], ["--no-rosegment"]
    linkers = [(["ld.bfd"], [], gnu, lld), (["ld.lld"], ["--flavor", "ld.lld"], lld, gnu)]
    if bald:
        linkers += [([bald, "--flavor", "ld.bfd"], [], gnu, lld), ([bald, "--flavor", "ld.lld"], ["--flavor", "ld.lld"], lld, gnu)]
    for number, (linker, flavor, option, other) in enumerate(linkers):
        # LLD takes an unknown keyword of -z with a warning.
        undone = ["-z", "separate-code"] if option == gnu else ["--rosegment"]
        for files in (["--eh-frame-hdr", main], [bare]):
            check_link([*linker, "-static"], ref, flavor, files, option, undone, other, f"{number}-{len(files)}")


def check_link(linker, ref, flavor, files, option, undone, other, name):
    shared, apart = Path(f"shared-{name}"), Path(f"apart-{name}")
    run(*linker, *option, "-o", shared, *files)
    run(*linker, *option, *undone, "-o", apart, *files)
    execute(shared, 42)
    execute(apart, 42)
    data = bytearray(shared.read_bytes())
    names = symbols(shared)
    constant, code, variable = (home(data, names[name][0]) for name in ("constant", "_start", "variable"))
    require(constant == code and code[1] == 5 and variable[1] == 6, (linker, constant, code, variable))
    require(home(apart.read_bytes(), symbols(apart)["constant"][0])[1] == 4, (linker, "the last option should win"))

    def audit(path, *options, reason=None):
        for mode in ("--audit", "--audit-stripped"):
            run(ref, mode, path, *flavor, *options, *files, failure=reason)

    # The first of the read-only tables that an audit reads.
    table = "expected read-only unwind data" if "--eh-frame-hdr" in files else "invalid GNU property mapping"
    audit(shared, *option)
    audit(shared, *undone, *option)
    audit(apart)
    # The option allows the shared load, but doesn't ask for it.
    audit(apart, *option)
    for wrong in ([], [*option, *undone], other):
        audit(shared, *wrong, reason=table)
    # Code that can be written or can't run, constants that can be written, and variables that can run or can't be written.
    for (pos, _), flags, reason in ((code, 7, table), (code, 4, ""), (code, 6, table), (variable, 7, ""), (variable, 4, ""), (variable, 5, "")):
        broken = data.copy()
        struct.pack_into("<I", broken, pos+4, flags)
        Path("wrong-flags").write_bytes(broken)
        audit("wrong-flags", *option, reason=reason)
    # The unwind data in the shared load still counts.
    if "--eh-frame-hdr" in files:
        start, count = struct.unpack_from("<Q", data, 32)[0], struct.unpack_from("<H", data, 56)[0]
        [index] = [struct.unpack_from("<Q", data, p+8)[0] for p in range(start, start+56*count, 56) if struct.unpack_from("<I", data, p)[0] == 0x6474e550]
        data[index+12] ^= 1
        Path("wrong-unwind").write_bytes(data)
        audit("wrong-unwind", *option, reason="unwind key disagrees with FDE")
