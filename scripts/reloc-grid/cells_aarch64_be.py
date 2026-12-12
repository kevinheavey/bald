"""aarch64_be grid: the cells of cells_aarch64.py, assembled and linked
big-endian (`as -EB`, `-m aarch64linuxb`; data big-endian, instructions
little-endian).

No big-endian glibc is at hand, so only the static outputs run
(qemu-aarch64_be); the other outputs are linked without libc and compared
by outcome (RUN:LINKED) and dynamic shape, and their mismatches take the
triage of their aarch64 twin cells (triage.TWIN).
"""

import cells_aarch64 as base

ARCH = "aarch64_be"
GNU_ONLY = base.GNU_ONLY
LLD_ONLY = base.LLD_ONLY
NO_ORACLE = base.NO_ORACLE
OTHER_OBJECT = base.OTHER_OBJECT
LIBDEF = base.LIBDEF
DYN_TYPES = base.DYN_TYPES
check_run_value = base.check_run_value
cell_source = base.cell_source
assembler = base.assembler


def enumerate_cells():
    return base.enumerate_cells(ARCH)
