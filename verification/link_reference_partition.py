"""Exercise keyed and direct global IDs on real ELF writer inputs."""

from pathlib import Path
import struct

from link_reference_tools import assemble, at, execute, require, run, symbol_table, symbols


def view(name, first, second):
    return f"""
        .section .rodata
        .globl {name}
    {name}:
        .quad {first}, {second}, regular_data, never_defined
        .reloc ., R_X86_64_SIZE64, {first}
        .quad 0
        .reloc ., R_X86_64_SIZE32, {second}
        .long 0,0
        .quad zero_lane
        .reloc ., R_X86_64_SIZE64, zero_lane
        .quad 0
        .weak never_defined
    """


def objects():
    caller = assemble("partition-caller", """
        .text
        .globl _start
    _start:
        xor %edi,%edi
        lea first_view(%rip),%rcx
        call accumulate
        lea second_view(%rip),%rcx
        call accumulate
        mov $60,%eax
        syscall
    accumulate:
        mov 0(%rcx),%rdx
        add (%rdx),%edi
        mov 8(%rcx),%rdx
        add (%rdx),%edi
        mov 16(%rcx),%rdx
        add (%rdx),%edi
        add 24(%rcx),%edi
        add 32(%rcx),%edi
        add 40(%rcx),%edi
        mov 48(%rcx),%rdx
        add (%rdx),%edi
        add 56(%rcx),%edi
        ret
        .data
        .globl regular_data
    regular_data: .long 11
        .weak key_last
    """ + view("first_view", "key_first", "key_last"))
    # Give the two files different symbol orders and far more global IDs
    # than caller slots. The weak key_last and regular_data references
    # both have strong definitions. Only never_defined should be zero.
    live = assemble("partition-live", """
        .data
        .globl key_first, key_last
        .weak regular_data
    key_first: .long 5
        .size key_first, .-key_first
    key_last: .long 19,9,9
        .size key_last, .-key_last
    """ + "".join(f".globl filler_{i}\nfiller_{i}: .long {i}\n" for i in range(192))
        + view("second_view", "key_last", "key_first"))
    # A selected member with no initialized contribution still owns a
    # global slot. Both files read its address and its declared size.
    zeros = assemble("partition-zeros", """
        .bss
        .balign 8
        .globl zero_lane
        .type zero_lane, @object
    zero_lane: .zero 9
        .size zero_lane, .-zero_lane
    """)
    # The GNU path shards at 2^14 lazy definitions and keeps the key
    # table at 2^16 lazy symbols. Put the dormant member last so the
    # reference can select both providers before scanning that member.
    dormant = assemble("partition-dormant", ".data\n"
        + "".join(f".globl absent_{i}\nabsent_{i}: .long 8\n" for i in range(1 << 14))
        + "".join(f".globl ignored_{i}\n" for i in range(3 << 14)))
    _, size, _ = symbol_table(Path(dormant).read_bytes())
    require(size // 24 > 1 << 16, "assembler discarded lazy symbol rows")
    archive = "partition.a"
    run("ar", "rcs", archive, live, zeros, dormant)
    return caller, live, zeros, archive


def check_image(path):
    execute(path, 120)
    image = path.read_bytes()
    syms = symbols(path)
    require("filler_191" in syms, "missing selected archive member")
    require(not any(name.startswith(("absent_", "ignored_")) for name in syms), path)
    zero, kind = syms["zero_lane"]
    require(kind == "B" and zero % 8 == 0, (path, zero, kind))
    a, b, direct = (syms[name][0] for name in ("key_first", "key_last", "regular_data"))
    first, second = (at(image, syms[name][0]) for name in ("first_view", "second_view"))
    for off, values in [(first, (a, b, direct, 0, 4, 12)), (second, (b, a, direct, 0, 12, 4))]:
        require(struct.unpack_from("<QQQQQI", image, off) == values, (path, off))
        require(struct.unpack_from("<QQ", image, off+48) == (zero, 9), (path, off))
    return image, first, second


def check_partition(ref, bald):
    caller, live, zeros, archive = objects()
    selected = (caller, live, zeros)
    baseline = Path("partition-reference")
    run(ref, "-o", baseline, *selected)
    run(ref, "--check", baseline, *selected)
    check_image(baseline)
    producers = {"gnu": ["ld.bfd"]}
    if bald:
        for flavor in ("ld.lld", "ld.bfd"):
            for workers in (1, 4):
                producers[f"{flavor}-{workers}"] = [
                    bald, "--flavor", flavor, "--no-incremental", "--no-fork", f"--threads={workers}",
                ]
    archived = "ld.bfd-4" if bald else "gnu"
    checked = {}
    for name, producer in producers.items():
        path = Path(f"partition-{name}")
        run(*producer, "-static", "--build-id=none", "-o", path, caller, archive)
        # Also have Lean select the members itself. One full scan suffices
        # for the large archive. Use the exact selected files on other runs.
        inputs = (caller, archive) if name == archived else selected
        run(ref, "--audit", path, *inputs)
        checked[name] = check_image(path)
    if bald:
        for flavor in ("ld.lld", "ld.bfd"):
            require(checked[f"{flavor}-1"][0] == checked[f"{flavor}-4"][0],
                    f"{flavor} output changed with worker count")
    # Redirect each file to the wrong keyed definition, then damage
    # the direct and weak slots, both SIZE widths and the BSS member.
    image, first, second = checked[archived]
    corruptions = [
        (first, image[first+8:first+16]),
        (second, image[second+8:second+16]),
        (first+16, bytes(8)),
        (second+24, struct.pack("<Q", 1)),
        (first+36, struct.pack("<I", 1)),
        (second+40, bytes(4)),
        (first+48, image[first:first+8]),
        (second+56, bytes(8)),
    ]
    for off, value in corruptions:
        damaged = bytearray(image)
        damaged[off:off+len(value)] = value
        bad = Path("bad-partition")
        bad.write_bytes(damaged)
        run(ref, "--audit", bad, *selected, failure="observed bytes")
    print(f"Partitioned archive IDs passed (external links {len(producers)}, corruptions {len(corruptions)})")
