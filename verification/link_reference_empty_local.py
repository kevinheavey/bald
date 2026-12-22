"""GNU ld can drop an empty writable section and its local start label."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_position, symbol_positions
from link_reference_tools import assemble, at, named_sections, require, run, symbols


def damaged(ref, path, inputs, section, local, end):
    data = path.read_bytes()
    entry = symbol_position(data, "_start")
    finish = symbol_position(data, end)
    start = symbols(path)["_start"][0]
    local_rows = symbol_positions(data, local)
    # Never replace an incorrect local row with a better global witness.
    cases = [(at(data, start+3), 1), (finish+8, 8), (finish+5, 2), (finish+16, 1)]
    if local_rows:
        row, = local_rows
        cases += [(row+8, 8), (row+4, 16), (row+16, 1)]
        # Hiding just the local name while keeping its section is not sufficient.
        lost = bytearray(data)
        struct.pack_into("<I", lost, row, 0)
        Path("bad-empty-object").write_bytes(lost)
        run(ref, "--audit", "bad-empty-object", *inputs, failure="ambiguous or missing")
    else:
        require(not list(named_sections(data, section)), (path, section))
        index = struct.unpack_from("<H", data, finish+6)[0]
        sec = struct.unpack_from("<Q", data, 40)[0] + index*64
        cases += [(finish+4, 1), (sec+24, 1), (sec+32, 1)]
        wrong = bytearray(data)
        wrong[finish+6:finish+8] = data[entry+6:entry+8]
        Path("bad-empty-object").write_bytes(wrong)
        run(ref, "--audit", "bad-empty-object", *inputs, failure="ambiguous or missing")
    for pos, mask in cases:
        wrong = bytearray(data)
        wrong[pos] ^= mask
        Path("bad-empty-object").write_bytes(wrong)
        run(ref, "--audit", "bad-empty-object", *inputs, failure="uncaught exception")


def check_empty_local(ref, producers):
    for section, local, end in ((".tm_clone_table", "__TMC_LIST__", "__TMC_END__"),
                                ("records", "head", "tail")):
        width = 8 if section == ".tm_clone_table" else 4
        begin = assemble("empty-begin", f"""
            .globl _start
            _start:
                lea {section}(%rip),%rax
                lea {end}(%rip),%rdx
                lea datum(%rip),%rcx
                cmp %rdx,%rax
                sete %dil
                movzbl %dil,%edi
                add $41,%edi
                mov $60,%eax
                syscall
            .data
            .balign 8
            .globl datum
            datum: .zero {width}
            .section {section},"aw",@progbits
            .p2align 3
            .local {local}
            .type {local},@object
            {local}:
        """)
        finish = assemble("empty-finish", f"""
            .section {section},"aw",@progbits
            .p2align 3
            .globl {end}
            .hidden {end}
            .type {end},@object
            {end}:
        """)
        inputs = [begin, finish]
        for _, path in images(ref, producers, "empty-"+local, inputs, 42):
            stripped(ref, path, inputs)
            damaged(ref, path, inputs, section, local, end)
    print("Checked omitted empty local objects, their surviving end symbols and placement.")
