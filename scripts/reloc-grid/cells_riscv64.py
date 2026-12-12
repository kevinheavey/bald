"""riscv64 grid: data-word fields and instruction forms x targets x outputs.

Same model as cells_x86_64.py; observe() returns its value in a0. Code is
assembled with relaxation on (GNU as's default, so R_RISCV_RELAX and
R_RISCV_ALIGN appear), and the `_norelax` forms repeat the relaxable
sequences under `.option norelax`. Cells naming relocations GNU as 2.42
cannot write (PLT32, GOT32_PCREL, TLSDESC) are assembled with llvm-mc.
"""

import cellkit as K
from cellkit import ABS_VALUE, DATA_S, FUNC_S, MISC, TLS, expr, is_dso, kind_of

WRITABLE = ["loc_d", "gs_d", "go_d", "dso_d"]

# type -> (width, signed load, kind). "diff" types are ADD/SUB pairs against
# the field's own label: S + A - P.
FIELD = {
    "64": (8, False, "abs"),
    "32": (4, False, "abs"),
    "32_PCREL": (4, True, "pc"),
    "PLT32": (4, True, "pc"),
    "GOT32_PCREL": (4, True, "gotpcrel"),
    "ADD64+SUB64": (8, False, "pc"),
    "ADD32+SUB32": (4, True, "pc"),
    "ADD16+SUB16": (2, True, "pc"),
    "ADD8+SUB8": (1, True, "pc"),
    "SET6+SUB6": (1, False, "six"),
    "SET8": (1, False, "narrow"),
    "SET16": (2, False, "narrow"),
    "SET32": (4, False, "narrow"),
    "SET_ULEB128+SUB_ULEB128": (4, False, "uleb"),
    "TLS_DTPREL32": (4, True, "dtp"),
    "TLS_DTPREL64": (8, False, "dtp"),
    "NONE": (8, False, "none"),
}
LOAD = {
    (8, False): "ld a0, 0(s1)",
    (4, False): "lwu a0, 0(s1)",
    (4, True): "lw a0, 0(s1)",
    (2, False): "lhu a0, 0(s1)",
    (2, True): "lh a0, 0(s1)",
    (1, False): "lbu a0, 0(s1)",
    (1, True): "lb a0, 0(s1)",
}
DIRECTIVE = {8: ".dword", 4: ".word", 2: ".half", 1: ".byte"}

NOREL = ".option push\n    .option norelax\n"
POP = ".option pop\n"
ADDR_T = DATA_S + FUNC_S + ["wu", "abs_sym"]
CALL_T = FUNC_S + ["wu"]
READBACK = "    lla a1, {S}\n    ld a0, 0(a1)\n"  # after storing 0x77 through the form

INSN = {
    "hi_lo": ("HI20+LO12_I", ADDR_T, "    lui a0, %hi({E})\n    addi a0, a0, %lo({E})\n", "fin"),
    "hi_lo_norelax": ("HI20+LO12_I", ADDR_T,
                      NOREL + "    lui a0, %hi({E})\n    addi a0, a0, %lo({E})\n" + POP, "fin"),
    "hi_ld": ("HI20+LO12_I(load)", DATA_S, "    lui a0, %hi({E})\n    ld a0, %lo({E})(a0)\n",
              "loaded"),
    "hi_sd": ("HI20+LO12_S", WRITABLE,
              "    li a2, 0x77\n    lui a1, %hi({E})\n    sd a2, %lo({E})(a1)\n" + READBACK,
              "stored"),
    "pcrel": ("PCREL_HI20+PCREL_LO12_I", ADDR_T + ["site"],
              "1:  auipc a0, %pcrel_hi({E})\n    addi a0, a0, %pcrel_lo(1b)\n", "fin"),
    "pcrel_norelax": ("PCREL_HI20+PCREL_LO12_I", ADDR_T,
                      NOREL + "1:  auipc a0, %pcrel_hi({E})\n    addi a0, a0, %pcrel_lo(1b)\n"
                      + POP, "fin"),
    "pcrel_sd": ("PCREL_HI20+PCREL_LO12_S", WRITABLE,
                 "    li a2, 0x77\n1:  auipc a1, %pcrel_hi({E})\n    sd a2, %pcrel_lo(1b)(a1)\n"
                 + READBACK, "stored"),
    "got": ("GOT_HI20+PCREL_LO12_I", ADDR_T,
            "1:  auipc a0, %got_pcrel_hi({S})\n    ld a0, %pcrel_lo(1b)(a0)\n", "fin"),
    "call": ("CALL_PLT", CALL_T, "    call {S}\n", "call"),
    "call_norelax": ("CALL_PLT", CALL_T, NOREL + "    call {S}\n" + POP, "call"),
    "call_old": ("CALL", CALL_T, "    .reloc ., R_RISCV_CALL, {S}\n    .reloc ., R_RISCV_RELAX, 0\n"
                 "    auipc ra, 0\n    jalr ra, 0(ra)\n", "call"),
    "tail": ("CALL_PLT(tail)", CALL_T, "    lla ra, 2f\n    tail {S}\n2:\n", "call"),
    "jal": ("JAL", ["loc_f", "gs_f", "go_f", "dso_f", "if_s", "wu"], "    jal ra, {S}\n", "call"),
    "branch": ("BRANCH", ["loc_f", "gs_f"], "    lla ra, 2f\n    beq zero, zero, {S}\n2:\n",
               "call"),
    "rvc_branch": ("RVC_BRANCH", ["loc_f"],
                   "    .option push\n    .option rvc\n    lla ra, 2f\n    li s0, 0\n"
                   "    c.beqz s0, {S}\n2:\n    .option pop\n", "call"),
    "rvc_jump": ("RVC_JUMP", ["loc_f", "gs_f"],
                 "    .option push\n    .option rvc\n    lla ra, 2f\n    c.j {S}\n2:\n"
                 "    .option pop\n", "call"),
    "rvc_lui": ("RVC_LUI", ["abs_sym"],
                "    .reloc ., R_RISCV_RVC_LUI, {E}\n    .half 0x6505\n"  # c.lui a0, 1
                "    addi a0, a0, %lo({E})\n", "fin"),
    "le": ("TPREL_HI20+TPREL_ADD+TPREL_LO12_I", TLS,
           "    lui a0, %tprel_hi({S})\n    add a0, a0, tp, %tprel_add({S})\n"
           "    addi a0, a0, %tprel_lo({S})\n", "tls"),
    "le_norelax": ("TPREL_HI20+TPREL_ADD+TPREL_LO12_I", TLS,
                   NOREL + "    lui a0, %tprel_hi({S})\n    add a0, a0, tp, %tprel_add({S})\n"
                   "    addi a0, a0, %tprel_lo({S})\n" + POP, "tls"),
    "le_sd": ("TPREL_LO12_S", ["tl_loc", "tg_s", "tg_o", "th_o"],
              "    li a2, 0x77\n    lui a1, %tprel_hi({S})\n    add a1, a1, tp, %tprel_add({S})\n"
              "    sd a2, %tprel_lo({S})(a1)\n    la.tls.ie a1, {S}\n    add a1, a1, tp\n"
              "    ld a0, 0(a1)\n", "stored"),
    "ie": ("TLS_GOT_HI20+PCREL_LO12_I", TLS, "    la.tls.ie a0, {S}\n    add a0, a0, tp\n", "tls"),
    "gd": ("TLS_GD_HI20+PCREL_LO12_I", TLS,
           "    la.tls.gd a0, {S}\n    call __tls_get_addr@plt\n", "tls"),
    "desc": ("TLSDESC_HI20+LOAD_LO12+ADD_LO12+CALL", TLS,
             "1:  auipc a0, %tlsdesc_hi({S})\n    ld a1, %tlsdesc_load_lo(1b)(a0)\n"
             "    addi a0, a0, %tlsdesc_add_lo(1b)\n    jalr t0, 0(a1), %tlsdesc_call(1b)\n"
             "    add a0, a0, tp\n", "tls"),
    "desc_norelax": ("TLSDESC_HI20+LOAD_LO12+ADD_LO12+CALL", TLS,
                     NOREL + "1:  auipc a0, %tlsdesc_hi({S})\n    ld a1, %tlsdesc_load_lo(1b)(a0)\n"
                     "    addi a0, a0, %tlsdesc_add_lo(1b)\n    jalr t0, 0(a1), %tlsdesc_call(1b)\n"
                     + POP + "    add a0, a0, tp\n", "tls"),
}

# GNU ld 2.44 ("internal error: unsupported relocation") and LLD 23 lack
# R_RISCV_RVC_LUI against a symbol: judged by the expected value.
NO_ORACLE = {"rvc_lui"}
GNU_ONLY = set()
LLVM_MC_RELOCS = ("R_RISCV_PLT32", "R_RISCV_GOT32_PCREL", "%tlsdesc", "R_RISCV_RVC_LUI")


def assembler(src):
    return "llvm-mc" if any(r in src for r in LLVM_MC_RELOCS) else None


PROLOGUE = ["    addi sp, sp, -32", "    sd ra, 24(sp)", "    sd s1, 16(sp)", "    sd s2, 8(sp)",
            "    sd s0, 0(sp)"]
EPILOGUE = ["    ld s0, 0(sp)", "    ld s2, 8(sp)", "    ld s1, 16(sp)", "    ld ra, 24(sp)",
            "    addi sp, sp, 32", "    ret"]

DYN_TYPES = {0: "NONE", 3: "RELATIVE", 4: "COPY", 5: "JUMP_SLOT", 6: "DTPMOD", 7: "DTPMOD",
             8: "DTPOFF", 9: "DTPOFF", 10: "TPOFF", 11: "TPOFF", 12: "TLSDESC",
             58: "IRELATIVE"}


class RiscvGrid:
    """The two ABIs share the catalogue and use different register widths."""

    def __init__(self, bits, fields, forms, prologue, epilogue):
        self.arch = f"riscv{bits}"
        self.fields = fields
        self.forms = forms
        self.prologue = prologue
        self.epilogue = epilogue
        self.mask = (1 << bits) - 1
        self.load = LOAD.copy()
        if bits == 32:
            self.load[4, False] = "lw a0, 0(s1)"
            self.deref = "    lw a0, 0(a0)"
            self.sentinel = 0x11223344
            self.magic, self.data_def, self.tls_def = K.word_defs(32, ".word", tls_size=8, tls_pad="    .zero 4\n")
        else:
            self.deref = "    ld a0, 0(a0)"
            self.sentinel = 0x1122334455667788
            self.magic, self.data_def, self.tls_def = K.word_defs(64, ".dword")
        self.objects = K.objects(self.data_def, self.func_def, self.ifunc_def, self.tls_def)
        self.finisher = K.finisher(self.magic, kind_of, load=self.deref + "\n",
                                   call="    jalr a0\n", site="    sub a0, a0, s1\n")
        # SET of an address truncates, so use layout-independent targets. SET fields
        # get no range ends: abs_sym's would not fit.
        self.field_targets = K.targets_for(
            self.fields, short_pc=["site"],
            by_kind={"narrow": ["abs_sym", "wu"], "gotpcrel": ADDR_T},
            by_type={"PLT32": FUNC_S + MISC},
        )
        self.field_addends = K.addends_for(self.fields, bits // 8, bounded=("abs",))
        self.field_site = K.field_sites(self.fields, DIRECTIVE, "R_RISCV_", 8, fills={
            "uleb": ".byte 0x80, 0x80, 0x80, 0x00", "six": ".byte 0x3f",
        })
        self.insn_cell = K.instruction_cells(
            self.forms, self.finisher,
            site="    lla s1, site\nsite:\n",
            subtract=lambda a: f"    li a2, {a}\n    sub a0, a0, a2\n",
            label="site",
        )

    def enumerate_cells(self):
        return K.enumerate_cells(self.arch, self.fields, self.field_targets, self.field_addends,
                                 self.forms, K.address_addends)

    def cell_source(self, c):
        return K.observe_source(c, self.field_cell, self.insn_cell, self.prologue, self.epilogue,
                                self.objects[0], text_site=False)

    @K.cached_cell
    def field_cell(self, t, sym, a, place):
        width, signed, rk = self.fields[t]
        pre = ""
        if rk == "dtp":
            # Module base = &tl_loc - DTPREL(tl_loc); the reference word shares the
            # field's section and type. &tl_loc comes from initial-exec, which
            # every output (static ones too) supports.
            pre = ("    la.tls.ie a0, tl_loc\n    add s2, a0, tp\n    lla s1, dtp_ref\n"
                   f"    {self.load[(width, signed)]}\n    sub s2, s2, a0\n")
        body = ["    lla s1, site"]
        expected, fin = None, ""
        if rk == "uleb":
            # decode the (padded) ULEB128 at s1
            body += ["    li a0, 0", "    li t1, 0", "    mv t2, s1",
                     "1:  lbu t0, 0(t2)", "    andi t3, t0, 0x7f", "    sll t3, t3, t1",
                     "    or a0, a0, t3", "    addi t1, t1, 7", "    addi t2, t2, 1",
                     "    andi t0, t0, 0x80", "    bnez t0, 1b"]
        else:
            body.append("    " + self.load[(width, signed)])
        if rk == "six":
            body.append("    andi a0, a0, 0x3f")
        if rk not in ("none", "six"):
            body.append(f"    li a2, {a & self.mask:#x}")
            body.append("    sub a0, a0, a2")
        if rk == "abs":
            fin, expected = self.finisher(sym)
        elif rk == "narrow":
            body.append(f"    li a2, {(1 << (width * 8)) - 1:#x}")
            body.append("    and a0, a0, a2")
            if sym in ("abs_sym", "wu"):
                expected = (ABS_VALUE if sym == "abs_sym" else 0) & ((1 << (width * 8)) - 1)
        elif rk in ("pc", "uleb"):
            body.append("    add a0, a0, s1")
            fin, expected = self.finisher(sym)
            if rk == "uleb" and sym == "abs_sym":
                fin, expected = "", None  # wraps: layout-dependent
        elif rk == "six":
            expected = a & 0x3F  # SET6 of P + A, then SUB6 of P
        elif rk == "gotpcrel":
            body.append("    add a0, a0, s1")
            body.append(self.deref)
            fin, expected = self.finisher(sym)
        elif rk == "dtp":
            body.append("    add a0, a0, s2")
            fin, expected = self.finisher(sym)
            if is_dso(sym):
                expected = None
        elif rk == "none":
            expected = self.sentinel
        return K.field_result(place, self.field_site(t, expr(sym, a)), pre, body, fin, expected)

    def func_def(self, name, vis=None, glob=True):
        return (f"    .text\n    .balign 4\n{K.head(name, vis, glob)}    .type {name}, @function\n"
                f"{name}:\n    li a0, {self.magic(name):#x}\n    ret\n    .size {name}, .-{name}\n")

    def ifunc_def(self, name, vis=None, glob=True):
        return (f"    .text\n    .balign 4\n{K.head(name, vis, glob)}"
                f"    .type {name}, @gnu_indirect_function\n{name}:\n    lla a0, {name}_impl\n"
                f"    ret\n    .size {name}, .-{name}\n{name}_impl:\n    li a0, {self.magic(name):#x}\n"
                "    ret\n")


grid = RiscvGrid(64, FIELD, INSN, PROLOGUE, EPILOGUE)
ARCH = grid.arch
SAME_OBJECT_DEFS, OTHER_OBJECT, LIBDEF = grid.objects
enumerate_cells = grid.enumerate_cells
cell_source = grid.cell_source
magic = grid.magic
data_def = grid.data_def
func_def = grid.func_def
ifunc_def = grid.ifunc_def
tls_def = grid.tls_def
