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
        .long 0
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
    # The GNU path shards at 2^14 lazy definitions and keeps the key
    # table at 2^16 lazy symbols. Keep this padding in a dormant member.
    dormant = assemble("partition-dormant", ".data\n"
        + "".join(f".globl absent_{i}\nabsent_{i}: .long 8\n" for i in range(1 << 14))
        + "".join(f".globl ignored_{i}\n" for i in range(3 << 14)))
    _, size, _ = symbol_table(Path(dormant).read_bytes())
    require(size // 24 > 1 << 16, "assembler discarded lazy symbol rows")
    archive = "partition.a"
    run("ar", "rcs", archive, dormant, live)
    return caller, live, archive


def check_image(path):
    execute(path, 102)
    image = path.read_bytes()
    syms = symbols(path)
    require("filler_191" in syms, "missing selected archive member")
    require(not any(name.startswith(("absent_", "ignored_")) for name in syms), path)
    a, b, direct = (syms[name][0] for name in ("key_first", "key_last", "regular_data"))
    first, second = (at(image, syms[name][0]) for name in ("first_view", "second_view"))
    for off, values in [(first, (a, b, direct, 0, 4, 12)), (second, (b, a, direct, 0, 12, 4))]:
        require(struct.unpack_from("<QQQQQI", image, off) == values, (path, off))
    return image, first, second


def check_partition(ref, bald):
    caller, live, archive = objects()
    # The reference sees the two selected files. Native producers must
    # extract exactly the same member from the full archive.
    baseline = Path("partition-reference")
    run(ref, "-o", baseline, caller, live)
    run(ref, "--check", baseline, caller, live)
    check_image(baseline)
    producers = {"gnu": ["ld.bfd"]}
    if bald:
        for flavor, workers in [("ld.lld", 4), ("ld.bfd", 1), ("ld.bfd", 4)]:
            producers[f"{flavor}-{workers}"] = [
                bald, "--flavor", flavor, "--no-incremental", "--no-fork", f"--threads={workers}",
            ]
    checked = {}
    for name, producer in producers.items():
        path = Path(f"partition-{name}")
        run(*producer, "-static", "--build-id=none", "-o", path, caller, archive)
        run(ref, "--audit", path, caller, live)
        checked[name] = check_image(path)
    if bald:
        require(checked["ld.bfd-1"][0] == checked["ld.bfd-4"][0],
                "GNU output changed with worker count")
    # Redirect each file to the wrong keyed definition, then damage
    # the direct and weak slots and each of the two SIZE widths.
    image, first, second = checked["ld.bfd-4" if bald else "gnu"]
    corruptions = [
        (first, image[first+8:first+16]),
        (second, image[second+8:second+16]),
        (first+16, bytes(8)),
        (second+24, struct.pack("<Q", 1)),
        (first+36, struct.pack("<I", 1)),
        (second+40, bytes(4)),
    ]
    for off, value in corruptions:
        damaged = bytearray(image)
        damaged[off:off+len(value)] = value
        bad = Path("bad-partition")
        bad.write_bytes(damaged)
        run(ref, "--audit", bad, caller, live, failure="observed bytes")
    print(f"Partitioned archive IDs passed {len(producers)} external images and {len(corruptions)} corruptions")
