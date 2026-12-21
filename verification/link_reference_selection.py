"""Exercise an archive rescan with two kinds of weak binding."""

from link_reference_tools import assemble, run


def archive_symbols():
    start = assemble("demand-start", """
        .global _start
        .weak optional
        _start:
            call front
            mov %eax, %edi
            movabs $optional, %rax
            add %eax, %edi
            mov $60, %eax
            syscall
    """)
    first = assemble("demand-first", """
        .global front, original
        front:
            call middle
            add chosen(%rip), %eax
            add original(%rip), %eax
            ret
        .data
        .weak chosen
        chosen:
        original: .long 5
    """)
    middle = assemble("demand-middle", """
        .global middle, chosen
        middle:
            call leaf
            ret
        .data
        chosen: .long 13
    """)
    leaf = assemble("demand-leaf", """
        .weak leaf
        leaf: mov $29, %eax
              ret
    """)
    spare = assemble("demand-spare", """
        .global leaf, optional, unused
        leaf: mov $91, %eax
              ret
        .data
        optional:
        unused: .long 1
    """)
    # Walk backwards twice. The pull for middle upgrades chosen, but
    # finding a weak leaf settles that demand. Optional alone cannot
    # pull the later strong leaf from the same member.
    archive = "demand.a"
    run("ar", "rcs", archive, leaf, spare, middle, first)
    return ("archive-symbols", 29 + 13 + 5, [start, archive], []), [start, leaf, middle, first]
