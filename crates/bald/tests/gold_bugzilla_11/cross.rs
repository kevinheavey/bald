//! Cross targets: SPARC64 relocations and register symbols, ARM exidx
//! layout and 64K pages, AArch64 branches into merge sections and erratum
//! 843419 stubs, and PowerPC64 conditional-branch stubs.

use super::*;

/// Gold PR 20441: gold rejected `R_SPARC_32` in a sparc64 shared library
/// (`check_non_pic`), which GNU ld allows by emitting dynamic `R_SPARC_32`
/// relocations. A `-shared` link with `.word sym` data must succeed.
#[test]
#[ignore = "Bald shares gold PR 20441: rejects R_SPARC_32 in a sparc64 shared library"]
fn pr_20441_sparc64_r_sparc_32_in_shared_library() {
    let Some(f) = Fixture::new(&["sparc64-linux-gnu-as"]) else { return };
    f.gas(
        "sparc64-linux-gnu-as",
        "s32",
        "\t.data\n\t.globl foo\n\t.align 4\nfoo:\t.word 7\n\t.globl table\ntable:\t.word foo\n\
         \t.word local\nlocal:\t.word 0\n",
        &["-64", "-KPIC"],
    );
    f.gold_ok(&["-shared", "-o", "s32.so", "s32.o"]);
    let relocs = f.readelf(&["-r"], "s32.so");
    let table = f.symbol("s32.so", "table").expect("table");
    for slot in [table, table + 4] {
        assert!(
            relocs.lines().any(|line| line.starts_with(&format!("{slot:016x}")) && line.contains("R_SPARC_32")),
            "no R_SPARC_32 for {slot:#x}:\n{relocs}"
        );
    }
}

/// Gold PR 20442: gold resolved a non-relaxed `R_SPARC_GOTDATA_OP_LOX10`
/// like `R_SPARC_GOT13`, so a `sethi`/`xor` pair cancelled bits 10-12 of a
/// GOT offset of 1024 or more. Every `sethi %gdop_hix22`/`xor
/// %gdop_lox10` pair must yield the symbol's GOT slot offset (or, when
/// relaxed to an `add`, its offset from the GOT).
#[test]
fn pr_20442_sparc_gotdata_op_lox10_large_got_offset() {
    let Some(f) = Fixture::new(&["sparc64-linux-gnu-as"]) else { return };
    let count = 200;
    let mut src = String::from("\t.text\n\t.globl f\n\t.type f,#function\nf:\n");
    for i in 0..count {
        src += &format!(
            "\tsethi %gdop_hix22(sym{i}), %g1\n\txor %g1, %gdop_lox10(sym{i}), %g1\n\
             \tldx [%l7 + %g1], %g1, %gdop(sym{i})\n"
        );
    }
    src += "\tretl\n\tnop\n\t.data\n";
    for i in 0..count {
        src += &format!("\t.globl sym{i}\n\t.type sym{i},#object\n\t.size sym{i},8\nsym{i}:\t.xword {i}\n");
    }
    f.gas("sparc64-linux-gnu-as", "gd", &src, &["-64", "-KPIC"]);
    f.gold_ok(&["-shared", "-o", "gd.so", "gd.o"]);
    let (got, _, _) = f.section("gd.so", ".got").expect(".got");
    let (text, _, _) = f.section("gd.so", ".text").expect(".text");
    let code = f.section_bytes("gd.so", ".text");
    let start = (f.symbol("gd.so", "f").expect("f") - text) as usize;
    let relocs = f.readelf(&["-r"], "gd.so");
    let slot_of = |name: &str| {
        relocs
            .lines()
            .find(|line| line.ends_with(&format!(" {name} + 0")))
            .map(|line| u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap())
    };
    for i in 0..count {
        let at = start + 12 * i;
        let (sethi, xor, load) = (be32(&code, at), be32(&code, at + 4), be32(&code, at + 8));
        assert_eq!(sethi >> 22, 0x0c, "sym{i}: not a sethi %g1 (op 00, rd 1, op2 100): {sethi:#010x}");
        let value = (u64::from(sethi & 0x3f_ffff) << 10) as i64 ^ sext(u64::from(xor & 0x1fff), 13);
        let name = format!("sym{i}");
        let expected = if (load >> 19) & 0x3f == 0x0b {
            slot_of(&name).unwrap_or_else(|| panic!("no GOT relocation for {name}:\n{relocs}")) as i64 - got as i64
        } else {
            f.symbol("gd.so", &name).expect("symbol") as i64 - got as i64
        };
        assert_eq!(value, expected, "{name}: sethi {sethi:#010x} xor {xor:#010x}");
    }
}

/// Gold PR 20443: `--gc-sections` crashed gold on sparc64 objects with
/// `STT_SPARC_REGISTER` symbols (from `.register %g2, #scratch`, present in
/// every glibc crt1.o). The link must succeed, collect the unused section,
/// keep the register symbols and run.
#[test]
fn pr_20443_sparc_register_symbols_with_gc_sections() {
    let Some(f) = Fixture::new(&["sparc64-linux-gnu-as", "qemu-sparc64-static"]) else { return };
    f.gas(
        "sparc64-linux-gnu-as",
        "reg",
        ".register %g2, #scratch\n.register %g3, #scratch\n.text\n.globl _start\n_start:\n\
         mov 7, %o0\n mov 1, %g1\n ta 0x6d\n.section .text.unused,\"ax\",@progbits\n\
         .globl unused\nunused: retl\n nop\n",
        &["-64"],
    );
    f.gold_ok(&["--gc-sections", "-o", "reg", "reg.o"]);
    let symbols = f.readelf(&["-s"], "reg");
    assert_eq!(symbols.lines().filter(|line| line.contains(" REGISTER ")).count(), 2, "{symbols}");
    assert!(f.symbol("reg", "unused").is_none(), "--gc-sections kept .text.unused");
    let run = f.qemu("qemu-sparc64-static", "/usr/sparc64-linux-gnu", "reg");
    assert_eq!(run.status.code(), Some(7), "{}", stderr(&run));
}

/// Gold PR 20462: a shared-library script with `PHDRS` and `.ARM.exidx`
/// put in both a `PT_LOAD` and a `PT_ARM_EXIDX` segment made gold lay
/// sections out twice ("address of section moves backward", internal
/// error). The link must succeed with the headers in the first `PT_LOAD`
/// and `PT_ARM_EXIDX` covering exactly `.ARM.exidx`.
#[test]
#[ignore = "Bald shares gold PR 20462: bogus layout with this PHDRS script; PT_ARM_EXIDX also spans the orphan .gnu.hash"]
fn pr_20462_arm_exidx_with_phdrs_script() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-as"]) else { return };
    f.gas("arm-linux-gnueabihf-as", "empty", ".text\n.fnstart\nnop\n.fnend\n", &[]);
    f.write(
        "rodso.ld",
        "SECTIONS {\n  . = 0 + SIZEOF_HEADERS;\n  .note : { *(.note*) } :rodata :note\n\
         .dynamic : { *(.dynamic) } :rodata :dynamic\n  .hash : { *(.hash) } :rodata\n\
         .gnu_hash : { *(.gnu_hash) }\n  .dynsym : { *(.dynsym) }\n  .dynstr : { *(.dynstr) }\n\
         .rela.plt : { *(.rela.plt*) }\n  .rel.plt : { *(.rel.plt*) }\n  .rela.dyn : { *(.rela.*) }\n\
         .rel.dyn : { *(.rel.*) }\n  .rodata : { *(.rodata .rodata.* .gnu.linkonce.r.*) } :rodata\n\
         .rodata1 : { *(.rodata1) }\n  .ARM.exidx : { *(.ARM.exidx*) } :rodata :exidx\n\
         .ARM.extab : { *(.ARM.extab*) } :rodata\n  .gcc_except_table : { *(.gcc_except_table*) }\n\
         .gnu_extab : { *(.gnu_extab*) }\n  .got : { *(.got*) }\n  .plt : { *(.plt*) }\n\
         . = ALIGN(CONSTANT(MAXPAGESIZE));\n\
         .text : {\n    *(.text .stub .text.* .gnu.linkonce.t.*)\n    PROVIDE_HIDDEN(_end = .);\n\
         . = ALIGN(CONSTANT(MAXPAGESIZE));\n  } :code\n}\n\
         PHDRS {\n  rodata PT_LOAD FLAGS(4) FILEHDR PHDRS;\n  code PT_LOAD FLAGS(5);\n\
         dynamic PT_DYNAMIC FLAGS(4);\n  note PT_NOTE;\n  exidx 0x70000001;\n}\n",
    );
    f.gold_ok(&["-shared", "-o", "foo.so", "empty.o", "-T", "rodso.ld"]);
    let phdrs = f.readelf(&["-l"], "foo.so");
    let segment = |kind: &str| -> Vec<u64> {
        let line = phdrs.lines().find(|line| line.trim_start().starts_with(kind)).unwrap_or_else(|| panic!("{kind}"));
        line.split_whitespace().skip(1).take(5).map(|field| u64::from_str_radix(&field[2..], 16).unwrap()).collect()
    };
    let load = segment("LOAD");
    assert_eq!((load[0], load[1]), (0, 0), "first PT_LOAD does not map the headers:\n{phdrs}");
    let (addr, offset, size) = f.section("foo.so", ".ARM.exidx").expect(".ARM.exidx");
    assert_eq!(segment("EXIDX"), vec![offset, addr, addr, size, size], "PT_ARM_EXIDX:\n{phdrs}");
}

/// Gold PR 20834: `-z max-page-size=0x10000 -z common-page-size=0x10000`
/// on ARM left the default text address (0x8000) below the page size and
/// hit an internal error in `do_write`. The program must link with every
/// `PT_LOAD` congruent modulo 64K and run.
#[test]
fn pr_20834_arm_64k_pages() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) else { return };
    f.cc(
        "arm-linux-gnueabihf-gcc",
        "hello.c",
        "#include <stdio.h>\nint main(void) { puts(\"hello\"); return 0; }\n",
        &[],
    );
    for mode in ["-no-pie", "-pie"] {
        f.driver_link_ok(
            "arm-linux-gnueabihf-gcc",
            &[mode, "-Wl,-z,max-page-size=0x10000,-z,common-page-size=0x10000", "-o", "hello", "hello.o"],
        );
        let phdrs = f.readelf(&["-l"], "hello");
        for line in phdrs.lines().filter(|line| line.trim_start().starts_with("LOAD")) {
            let fields: Vec<u64> = line
                .split_whitespace()
                .skip(1)
                .map(|field| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap_or(0))
                .collect();
            assert_eq!(fields[0] % 0x10000, fields[1] % 0x10000, "{mode}: {line}");
            assert_eq!(*fields.last().unwrap(), 0x10000, "{mode}: {line}");
        }
        let run = f.qemu("qemu-arm-static", "/usr/arm-linux-gnueabihf", "hello");
        assert_eq!(stdout(&run), "hello\n", "{mode}: {}", stderr(&run));
    }
}

/// The target of the AArch64 `bl` at `at` in `exe`.
fn bl_target(f: &Fixture, exe: &str, at: u64) -> u64 {
    let (text, _, _) = f.section(exe, ".text").expect(".text");
    let word = le32(&f.section_bytes(exe, ".text"), (at - text) as usize);
    assert_eq!(word >> 26, 0b100101, "not a bl: {word:#010x}");
    at.wrapping_add_signed(sext(u64::from(word & 0x3ff_ffff), 26) * 4)
}

/// Gold PR 20807: on AArch64 a `bl` to a local object in an `SHF_MERGE`
/// section (relocated against the section symbol) hit an internal error in
/// `set_merged_symbol_value`. The link must not crash.
#[test]
fn pr_20807_aarch64_branch_into_merge_section_no_crash() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as"]) else { return };
    f.gas("aarch64-linux-gnu-as", "goldbug", GOLDBUG, &[]);
    no_crash(&f.gold(&["-o", "goldbug", "goldbug.o"]), "bl into .rodata.cst16");
}

/// Gold PR 20920 (follow-up to 20807): gold rejected the same branch with
/// "cannot handle branch to local in a merged section" although GNU ld
/// links it. The `bl` must reach `cst16_sym`.
#[test]
fn pr_20920_aarch64_branch_into_merge_section_resolves() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as"]) else { return };
    f.gas("aarch64-linux-gnu-as", "goldbug", GOLDBUG, &[]);
    f.gold_ok(&["-o", "goldbug", "goldbug.o"]);
    let start = f.symbol("goldbug", "_start").expect("_start");
    assert_eq!(Some(bl_target(&f, "goldbug", start)), f.symbol("goldbug", "cst16_sym"));
}

const GOLDBUG: &str = ".text\n.globl _start\n_start:\nbl cst16_sym\n\n.type cst16_sym,@object\n\
    .section .rodata.cst16,\"aM\",@progbits,16\ncst16_sym: .zero 16\n.size cst16_sym,16\n";

/// Gold PR 20765: with `--fix-cortex-a53-843419`, erratum stub addresses
/// were not updated when long-branch stubs moved code between relaxation
/// passes (internal error in `fix_errata`), and some erratum sites were
/// silently left unpatched. With a far call needing a stub and an erratum
/// sequence at page offset 0xff8, the erratum load must be moved to a stub
/// that branches back, and the program must run correctly.
#[test]
fn pr_20765_aarch64_erratum_843419_with_long_branch_stubs() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as", "qemu-aarch64-static"]) else { return };
    f.gas(
        "aarch64-linux-gnu-as",
        "ea",
        ".text\n.globl _start\n_start:\n\tbl far_func\n\tbl check\n\tmov x8, #93\n\tsvc #0\n",
        &[],
    );
    f.gas(
        "aarch64-linux-gnu-as",
        "eb",
        ".text\n.p2align 12\n.globl check\ncheck:\n\tb 1f\n\t.space 0xff8 - 4\n\
         1:\tadrp x9, data\n\tstr x1, [sp, #-16]!\n\tldr x0, [x9, #:lo12:data]\n\tadd sp, sp, #16\n\tret\n",
        &[],
    );
    f.gas(
        "aarch64-linux-gnu-as",
        "ef",
        ".section .far,\"ax\",@progbits\n.globl far_func\nfar_func:\n\tmov x1, #5\n\tret\n\
         .section .fardata,\"aw\",@progbits\n.p2align 3\n.globl data\ndata: .quad 42\n",
        &[],
    );
    f.write(
        "e.t",
        "SECTIONS\n{\n  . = 0x400000 + SIZEOF_HEADERS;\n  .text : { *(.text) }\n\
         .far 0x20000000 : { *(.far) }\n  .fardata 0x30000000 : { *(.fardata) }\n}\n",
    );
    f.gold_ok(&["--fix-cortex-a53-843419", "-T", "e.t", "-o", "e", "ea.o", "eb.o", "ef.o"]);
    let (text, _, _) = f.section("e", ".text").expect(".text");
    let code = f.section_bytes("e", ".text");
    let word = |addr: u64| le32(&code, (addr - text) as usize);
    let adrp = f.symbol("e", "check").expect("check") + 0xff8;
    assert_eq!(word(adrp) & 0x9f00_0000, 0x9000_0000, "no adrp at {adrp:#x}");
    let patched = word(adrp + 8);
    assert_eq!(patched >> 26, 0b000101, "erratum load at {:#x} left in place: {patched:#010x}", adrp + 8);
    let stub = (adrp + 8).wrapping_add_signed(sext(u64::from(patched & 0x3ff_ffff), 26) * 4);
    assert_eq!(word(stub), 0xf940_0120, "stub does not start with the moved ldr");
    let back = word(stub + 4);
    assert_eq!(back >> 26, 0b000101, "stub does not branch back");
    assert_eq!((stub + 4).wrapping_add_signed(sext(u64::from(back & 0x3ff_ffff), 26) * 4), adrp + 12);
    let run = f.qemu("qemu-aarch64-static", "/usr/aarch64-linux-gnu", "e");
    assert_eq!(run.status.code(), Some(42), "{}", stderr(&run));
}

/// Gold PR 20523: on PowerPC64 a section holding a conditional branch
/// (`R_PPC64_REL14`) to code in a distant output section was grouped as if
/// it only had 24-bit branches, so the stub was out of reach ("relocation
/// overflow"). The link must succeed and the branch must reach its target.
#[test]
fn pr_20523_ppc64_conditional_branch_stub_grouping() {
    let Some(f) = Fixture::new(&["powerpc64le-linux-gnu-as", "qemu-ppc64le-static"]) else { return };
    f.gas(
        "powerpc64le-linux-gnu-as",
        "p",
        "\t.abiversion 2\n\t.text\n\t.globl _start\n_start:\n\tbl 1f\n1:\tmflr 12\n\
         \taddis 2, 12, (.TOC.-1b)@ha\n\taddi 2, 2, (.TOC.-1b)@l\n\tbl alt\n\tnop\n\tli 0, 1\n\tsc\n\
         \t.globl target\ntarget:\n\tli 3, 42\n\tblr\n\
         \t.section __ftr_alt_97,\"ax\",@progbits\n\t.globl alt\nalt:\n\tli 3, 0\n\tcmpdi 3, 0\n\
         \tbeq target\n\tli 3, 1\n\tblr\n",
        &["-a64"],
    );
    f.write(
        "p.t",
        "SECTIONS\n{\n  . = 0x10000000 + SIZEOF_HEADERS;\n  .text : { *(.text) }\n  . = ALIGN(0x10000);\n\
         .got : { *(.got) }\n  . = ALIGN(0x10000) + 0x100000;\n\
         .__ftr_alternates.text : { *(__ftr_alt*) }\n}\n",
    );
    f.gold_ok(&["-T", "p.t", "-o", "p", "p.o"]);
    let run = f.qemu("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", "p");
    assert_eq!(run.status.code(), Some(42), "{}", stderr(&run));
}
