"""armeb grid: the cells of cells_arm.py, assembled big-endian (BE32
objects, `as -EB`) and linked `-m armelfb_linux_eabi --be8` (every linker,
as ARMv7 big-endian Linux needs BE8 images).

No big-endian glibc is at hand, so only the static outputs run
(qemu-armeb); the other outputs are linked without libc and compared by
outcome (RUN:LINKED) and dynamic shape, and their mismatches take the
triage of their arm twin cells (triage.TWIN).
"""

import cells_arm as base

ARCH = "armeb"
GNU_ONLY = base.GNU_ONLY
LLD_ONLY = base.LLD_ONLY
NO_ORACLE = base.NO_ORACLE
OTHER_OBJECT = base.OTHER_OBJECT
LIBDEF = base.LIBDEF
DYN_TYPES = base.DYN_TYPES
cell_source = base.cell_source
check_run_value = base.check_run_value
assembler = base.assembler


def post_assemble(cell, path):
    """cells_arm.post_assemble, with big-endian PREL31 fields."""
    base.post_assemble(cell, path, endian=">")


def enumerate_cells():
    return base.enumerate_cells(ARCH)
