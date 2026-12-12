"""riscv32 (ilp32d) grid: RV32 forms of the riscv64 cells (`-m elf32lriscv`).
Use word loads and stores, 32-bit magic words and field extremes, and omit
the 64-bit fields. Keep the same stack layout and TLS object sizes.

No riscv32 glibc is at hand, so only the static outputs run
(qemu-riscv32); the other outputs are linked without libc and compared by
outcome (RUN:LINKED) and dynamic shape.
"""

import cells_riscv64 as base

GNU_ONLY = base.GNU_ONLY
NO_ORACLE = base.NO_ORACLE
DYN_TYPES = base.DYN_TYPES
assembler = base.assembler
kind_of = base.kind_of


def word_ops(asm):
    return asm.replace("    ld ", "    lw ").replace("    sd ", "    sw ")


FIELD = {t: spec for t, spec in base.FIELD.items() if spec[0] <= 4}
FIELD["NONE"] = (4, False, "none")
INSN = {name: (rtype, targets, word_ops(asm), how)
        for name, (rtype, targets, asm, how) in base.INSN.items()}
PROLOGUE = [word_ops(line) for line in base.PROLOGUE]
EPILOGUE = [word_ops(line) for line in base.EPILOGUE]

grid = base.RiscvGrid(32, FIELD, INSN, PROLOGUE, EPILOGUE)
ARCH = grid.arch
SAME_OBJECT_DEFS, OTHER_OBJECT, LIBDEF = grid.objects
enumerate_cells = grid.enumerate_cells
cell_source = grid.cell_source
magic = grid.magic
data_def = grid.data_def
func_def = grid.func_def
ifunc_def = grid.ifunc_def
tls_def = grid.tls_def
