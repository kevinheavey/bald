//! RISC-V and LoongArch reproducers.

use bald_test_support_base::elf_core::TestDir;

use crate::support::{
    bytes_at, clang, clang_targets, file_size, lld_ok, mc, mc_targets, readelf, section, segments, symbol_value, tool,
    write,
};

/// LLD #51490: `ld.lld -r -m elf32lriscv -b binary` writes e_flags 0, and the
/// data-only object then cannot be linked with ilp32d code ("different
/// floating-point ABI"). GNU ld exempts objects without code from the
/// float-ABI check; the final link must succeed with the double-float ABI.
#[test]
#[ignore = "Bald shares LLD #51490: as ld.lld it refuses to link a -b binary object (e_flags 0) with ilp32d code"]
fn lld_51490_binary_blob_links_with_double_float_code() {
    let triple = "riscv32";
    if !mc_targets(triple) {
        return;
    }
    let t = TestDir::new();
    mc(&t, triple, "rv", ".globl _start\n_start: fadd.d fa0, fa0, fa1\nret\n", &["-mattr=+d", "-target-abi=ilp32d"]);
    write(&t, "blob.bin", "kernel image\n");
    lld_ok(&t, &["-r", "-m", "elf32lriscv", "-b", "binary", "blob.bin", "-o", "blob.o"]);
    lld_ok(&t, &["rv.o", "blob.o", "-o", "out"]);
    let header = readelf(&t, &["-h"], "out");
    assert!(header.contains("double-float ABI"), "{header}");
}

/// LLD #72405: with `--relax-gp`, a `lui` shared by two loads was deleted when
/// only the first load could reach its target from gp; the second was left
/// indexing the now-unset register. Either both loads use gp or the `lui`
/// stays.
#[test]
fn lld_72405_gp_relaxation_keeps_lui_needed_by_out_of_range_access() {
    let triple = "riscv32-unknown-elf";
    if !mc_targets(triple) {
        return;
    }
    let t = TestDir::new();
    // The issue relies on LLD defining __global_pointer$ for --undefined;
    // define it explicitly at .sdata + 0x800, where LLD puts it.
    mc(
        &t,
        triple,
        "a",
        ".global _start\n_start:\n  lui a1, %hi(Var0)\n  lw a0, %lo(Var0)(a1)\n  lw a1, %lo(Var0+4)(a1)\n\
         .section .sdata,\"aw\"\nfoo:\n.globl __global_pointer$\n.set __global_pointer$, foo + 0x800\n\
         .word 0\n.space 4091\nVar0:\n.quad 0\n.size Var0, 8\n",
        &["-mattr=+relax"],
    );
    lld_ok(&t, &["--relax-gp", "--undefined=__global_pointer$", "a.o", "-o", "out"]);
    let dump = tool(&t, "llvm-objdump", &["-d", "--no-show-raw-insn", "out"]);
    let body: Vec<&str> =
        dump.split("<_start>:\n").nth(1).expect("_start").lines().take_while(|line| !line.trim().is_empty()).collect();
    let loads: Vec<&&str> = body.iter().filter(|line| line.contains("\tlw\t")).collect();
    assert_eq!(loads.len(), 2, "{dump}");
    if !body.iter().any(|line| line.contains("\tlui\t")) {
        for load in loads {
            assert!(load.contains("(gp)"), "lui deleted, but a load still uses its register: {load}\n{dump}");
        }
    }
}

/// LLD #80336: with a MEMORY region, the VMA after a `.tbss` output section
/// was advanced by the `.tbss` size; TLS NOBITS occupies no address space,
/// so `.bss.b` must start where `.tbss.a` does (as with GNU ld).
#[test]
#[ignore = "Bald shares LLD #80336: as ld.lld it advances the MEMORY region's location past .tbss"]
fn lld_80336_tbss_does_not_advance_memory_region() {
    let target = "riscv32";
    if !clang_targets(target, false) {
        return;
    }
    let t = TestDir::new();
    let object = clang(
        &t,
        target,
        "1.c",
        "__thread int a = 0;\nint b = 10;\nint data = 100;\nint foo() { return a + b; }\n",
        &["-ffunction-sections", "-fdata-sections", "-G0", "-fno-asynchronous-unwind-tables"],
    );
    write(
        &t,
        "script.t",
        "MEMORY {\n  MYMEM (rwx) : ORIGIN = 0x1000, LENGTH = 0x80000\n}\nSECTIONS {\n\
         .foo : { *(.text.foo) } > MYMEM\n  .tbss.a : { *(.tbss.a) } > MYMEM\n\
         .bss.b : { *(.data.b) } > MYMEM\n  .data : { *(.data*) } > MYMEM\n}\n",
    );
    lld_ok(&t, &["-m", "elf32lriscv", &object, "-T", "script.t", "-o", "out"]);
    let tbss = section(&t, "out", ".tbss.a");
    let next = section(&t, "out", ".bss.b");
    assert_eq!(next.address, tbss.address, ".bss.b must not be pushed past .tbss.a");
}

/// LLD #81657: in a single PT_LOAD, LLD turned every NOBITS output section
/// (`. = . + 1M`) into PROGBITS, including trailing ones that GNU ld keeps
/// NOBITS, inflating the file by 2 MiB.
#[test]
#[ignore = "Bald shares LLD #81657: as ld.lld it writes the trailing 1 MiB NOBITS sections as PROGBITS"]
fn lld_81657_trailing_bss_sections_stay_nobits() {
    let target = "riscv32";
    if !clang_targets(target, false) {
        return;
    }
    let t = TestDir::new();
    let object = clang(
        &t,
        target,
        "1.c",
        "int foo() { return 0; }\nint bar() { return 0; }\n",
        &["-ffunction-sections", "-fno-asynchronous-unwind-tables"],
    );
    write(
        &t,
        "script.t",
        "PHDRS {\n  A PT_LOAD;\n}\nSECTIONS {\n  .foo : { *(.text) *(.text.foo) } :A\n\
         .b1 : { . = . + 100; } :A\n  .b2 : { . = . + 100; } :A\n  .bar : { *(.text.bar) } :A\n\
         .b3 : { . = . + 1M;} : A\n  .b4 : { . = . + 1M;} : A\n}\n",
    );
    lld_ok(&t, &[&object, "-T", "script.t", "-o", "out"]);
    for name in [".b3", ".b4"] {
        let trailing = section(&t, "out", name);
        assert_eq!(trailing.kind, "NOBITS", "{trailing:?}");
    }
    assert!(file_size(&t, "out") < 512 * 1024, "the trailing NOBITS sections take no file space");
}

/// LLD #82752: `x = _start + 1;` in a script with a `.word x` reference made
/// LLD fail with "assignment to symbol x does not converge"; GNU ld links.
#[test]
fn lld_82752_script_symbol_assignment_converges() {
    let triple = "riscv32";
    if !mc_targets(triple) {
        return;
    }
    let t = TestDir::new();
    mc(
        &t,
        triple,
        "converge",
        "  .text\n  .global _start\n_start:\n  call _start\n  .data\n  .global y\ny:\n  .word x\n",
        &["-mattr=+relax"],
    );
    write(&t, "converge.ld", "x = _start + 1;\n");
    lld_ok(&t, &["converge.o", "-T", "converge.ld", "-o", "out"]);
    let start = symbol_value(&t, "out", "_start");
    assert_eq!(symbol_value(&t, "out", "x"), start + 1);
    let y = symbol_value(&t, "out", "y");
    assert_eq!(u32::from_le_bytes(bytes_at(&t, "out", y, 4).try_into().unwrap()) as u64, start + 1);
}

/// Evaluate the straight-line `lui`/`add tp`/`addi` code of a function and
/// return the TP offset left in a0, which must be TP-relative.
fn tp_offset_in_a0(t: &TestDir, file: &str, function: &str) -> i64 {
    // Each register is (multiple of tp, constant).
    let mut regs = [(0i64, 0i64); 32];
    regs[4] = (1, 0);
    let start = symbol_value(t, file, function);
    for index in 0..8 {
        let word = u32::from_le_bytes(bytes_at(t, file, start + 4 * index, 4).try_into().unwrap());
        let (opcode, rd, funct3) = (word & 0x7f, ((word >> 7) & 31) as usize, (word >> 12) & 7);
        let (rs1, rs2) = (((word >> 15) & 31) as usize, ((word >> 20) & 31) as usize);
        let value = match (opcode, funct3) {
            (0x37, _) => (0, (word & 0xffff_f000) as i32 as i64),
            (0x13, 0) => (regs[rs1].0, regs[rs1].1 + ((word as i32) >> 20) as i64),
            (0x33, 0) if word >> 25 == 0 => (regs[rs1].0 + regs[rs2].0, regs[rs1].1 + regs[rs2].1),
            (0x67, _) => break,
            _ => panic!("{function}: unexpected instruction {word:#010x}"),
        };
        if rd != 0 {
            regs[rd] = value;
        }
    }
    assert_eq!(regs[10].0, 1, "{function} returns a tp-relative address");
    regs[10].1
}

/// LLD #84743: when PT_TLS has `p_vaddr % p_align != 0` (a 1-byte `.tdata`
/// and a 64 KiB-aligned `.tbss`), RISC-V TP offsets must include that
/// misalignment, but LLD's local-exec relaxation used the raw symbol offset,
/// so `tdata1` and `tbss1` came out inconsistent with each other.
#[test]
fn lld_84743_tls_le_offsets_account_for_segment_misalignment() {
    let target = "riscv64-linux-gnu";
    if !clang_targets(target, false) {
        return;
    }
    let t = TestDir::new();
    let object = clang(
        &t,
        target,
        "repro.c",
        "__thread char tdata1 = 13;\n__thread char tbss1[0x10000] __attribute__((aligned(0x10000)));\n\
         void* get_tdata1() { return &tdata1; }\nvoid* get_tbss1() { return &tbss1; }\n",
        &["-march=rv64g", "-Os", "-fno-asynchronous-unwind-tables"],
    );
    lld_ok(&t, &[&object, "-e", "get_tdata1", "-o", "out"]);
    let (_, tls_vaddr, ..) = segments(&t, "out").into_iter().find(|segment| segment.0 == "TLS").expect("PT_TLS");
    let tdata1 = tp_offset_in_a0(&t, "out", "get_tdata1");
    let tbss1 = tp_offset_in_a0(&t, "out", "get_tbss1");
    assert_eq!(tbss1 % 0x10000, 0, "tbss1 is 64 KiB aligned and TP is p_align aligned (PT_TLS at {tls_vaddr:#x})");
    let distance = symbol_value(&t, "out", "tbss1") as i64 - symbol_value(&t, "out", "tdata1") as i64;
    assert_eq!(
        tbss1 - tdata1,
        distance,
        "TP offsets keep the variables' distance: tdata1 {tdata1:#x}, tbss1 {tbss1:#x}"
    );
}

/// LLD #94668: a PHDRS segment whose only output section is empty was dropped;
/// GNU ld emits the empty PT_LOAD the script asked for.
#[test]
#[ignore = "Bald shares LLD #94668: as ld.lld it omits a PHDRS PT_LOAD holding only an empty section"]
fn lld_94668_empty_phdrs_segment_is_emitted() {
    let target = "riscv32";
    if !clang_targets(target, false) {
        return;
    }
    let t = TestDir::new();
    let object = clang(
        &t,
        target,
        "1.c",
        "int foo() { return 0; }\nint bar() { return 0; }\n",
        &["-ffunction-sections", "-fdata-sections", "-fno-asynchronous-unwind-tables"],
    );
    write(
        &t,
        "script.t",
        "PHDRS {\n  A PT_LOAD;\n  B PT_LOAD;\n  C PT_LOAD;\n}\nSECTIONS {\n  .foo : { *(.text.foo) } :A\n\
         .empty (0x12ccc) : AT(0x4000) { } :B\n  .bar : { *(.text.bar) } :C\n\
         /DISCARD/ : { *(.riscv.attributes) }\n}\n",
    );
    lld_ok(&t, &[&object, "-T", "script.t", "-o", "out"]);
    let loads = segments(&t, "out").into_iter().filter(|segment| segment.0 == "LOAD").count();
    assert_eq!(loads, 3, "{}", readelf(&t, &["-l"], "out"));
}

/// LLD #64890: R_LARCH_ALIGN (type 102), which the assembler emits for
/// alignment in relaxable code, was an "unknown relocation". It must link,
/// with the aligned label still aligned.
#[test]
fn lld_64890_loongarch_align_relocation_links() {
    let triple = "loongarch64";
    if !mc_targets(triple) {
        return;
    }
    let t = TestDir::new();
    mc(&t, triple, "a", ".text\n.globl _start\n_start:\nnop\n.p2align 4\n.globl foo\nfoo:\nret\n", &["-mattr=+relax"]);
    assert!(readelf(&t, &["-r"], "a.o").contains("R_LARCH_ALIGN"), "the input needs an R_LARCH_ALIGN");
    for mode in ["--relax", "--no-relax"] {
        lld_ok(&t, &[mode, "a.o", "-o", "out"]);
        assert_eq!(symbol_value(&t, "out", "foo") % 16, 0, "{mode}: foo stays 16-byte aligned");
    }
}
