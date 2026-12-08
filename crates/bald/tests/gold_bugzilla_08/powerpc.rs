//! PowerPC: ppc32 PIE dynamic relocations against section symbols,
//! ppc64 ELFv1 `.opd` symbols whose code was discarded, merged string
//! alignment and branches to ignored undefined symbols.

use super::*;

/// Gold PR 17566: a ppc32 `-pie` link (the kernel's zImage wrapper) with
/// absolute data relocations against local section symbols hit an
/// internal error in set_is_section_symbol, because gold added the
/// dynamic relocations with add_local instead of add_local_section. The
/// link must succeed with R_PPC_RELATIVE relocations to the right
/// addresses.
#[test]
fn pr_17566_ppc32_pie_section_symbol_relocs() {
    let Some(f) = Fixture::new(&["powerpc-linux-gnu-as"]) else { return };
    f.gas(
        "powerpc-linux-gnu-as",
        "p",
        "\t.text\n\t.globl _zimage_start\n_zimage_start:\n\tblr\n\t.section .rodata\n\t.p2align 2\n\
         .Lstr:\t.string \"x\"\n\t.data\n\t.p2align 2\n\t.globl ptrs\nptrs:\n\t.long .Lstr\n\t.long .Lloc\n\
         .Lloc:\t.long 7\n",
        &["-a32"],
    );
    assert!(f.readelf(&["-r"], "p.o").contains("R_PPC_ADDR32           00000000   .rodata + 0"));
    f.write(
        "zImage.lds",
        "OUTPUT_ARCH(powerpc:common)\nENTRY(_zimage_start)\nEXTERN(_zimage_start)\nSECTIONS\n{\n\
         .text : { _start = .; *(.text) *(.fixup) _etext = .; }\n  . = ALIGN(4096);\n\
         .data : { *(.rodata*) *(.data*) *(.sdata*) *(.got2) }\n  .dynsym : { *(.dynsym) }\n\
         .dynstr : { *(.dynstr) }\n  .dynamic : { __dynamic_start = .; *(.dynamic) }\n\
         .hash : { *(.hash) }\n  .interp : { *(.interp) }\n  .rela.dyn : { *(.rela*) }\n\
         . = ALIGN(4096);\n  .bss : { _edata = .; __bss_start = .; *(.sbss) *(.bss) *(COMMON) _end = . ; }\n}\n",
    );
    let out = f.gold(&["-m", "elf32ppc", "-T", "zImage.lds", "-Ttext", "0x20000000", "-pie", "-o", "zImage", "p.o"]);
    no_crash(&out, "ppc32 -pie");
    assert!(out.status.success(), "{}", stderr(&out));
    let ptrs = f.symbol("zImage", "ptrs").expect("ptrs");
    let (data, _, _) = f.section("zImage", ".data").unwrap();
    let relocs = f.readelf(&["-r"], "zImage");
    let entries: Vec<(u64, &str, u64)> = relocs
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let offset = u64::from_str_radix(fields.first()?, 16).ok()?;
            Some((offset, *fields.get(2)?, u64::from_str_radix(fields.last()?, 16).ok()?))
        })
        .collect();
    // .rodata ("x\0", padded to 4) comes first in .data, then ptrs.
    let expected = [(ptrs, "R_PPC_RELATIVE", data), (ptrs + 4, "R_PPC_RELATIVE", ptrs + 8)];
    assert_eq!(entries, expected, "{relocs}");
}

/// Gold PR 17670: on ppc64 (ELFv1) a call to a weak function whose
/// `.opd` entry pointed into a discarded COMDAT group (the group was kept
/// from another object that did not define the symbol) hit an internal
/// error in symval_for_branch. The symbol must become undefined weak and
/// the call go through a PLT stub, as GNU ld does.
#[test]
fn pr_17670_ppc64_opd_symbol_in_discarded_group() {
    let Some(f) = Fixture::new(&["powerpc64-linux-gnu-as"]) else { return };
    let as64 = |name: &str, source: &str| f.gas("powerpc64-linux-gnu-as", name, source, &["-a64"]);
    as64(
        "a",
        "\t.section .text.f2,\"axG\",@progbits,grp,comdat\n\t.section .opd,\"aw\"\n\t.align 3\n\t.weak f2\n\
         f2:\t.quad .L.f2,.TOC.@tocbase,0\n\t.section .text.f2,\"axG\",@progbits,grp,comdat\n\
         \t.type f2,@function\n.L.f2:\n\tblr\n",
    );
    as64(
        "b",
        "\t.section .text.f2,\"axG\",@progbits,grp,comdat\n\t.section .opd,\"aw\"\n\t.align 3\n\t.weak f1\n\
         f1:\t.quad .L.f2,.TOC.@tocbase,0\n\t.weak f2\nf2:\t.quad .L.f2,.TOC.@tocbase,0\n\
         \t.section .text.f2,\"axG\",@progbits,grp,comdat\n\t.type f1,@function\n\t.type f2,@function\n\
         .L.f2:\n\tnop\n\tblr\n\t.section .opd,\"aw\"\n\t.align 3\n\t.globl caller\n\
         caller:\t.quad .L.caller,.TOC.@tocbase,0\n\t.text\n\t.type caller,@function\n.L.caller:\n\
         \tmflr 0\n\tstd 0,16(1)\n\tstdu 1,-112(1)\n\tbl f1\n\tnop\n\taddi 1,1,112\n\tld 0,16(1)\n\
         \tmtlr 0\n\tblr\n",
    );
    // Bald's ld.gold has LLD semantics, which reject ELFv1; GNU ld's
    // personality links it like gold.
    let out = f.bfd(&["-m", "elf64ppc", "-shared", "-o", "c.so", "a.o", "b.o"]);
    no_crash(&out, "branch to discarded .opd symbol");
    assert!(out.status.success(), "{}", stderr(&out));
    let syms = f.readelf(&["--dyn-syms"], "c.so");
    let f1 = syms.lines().find(|l| l.ends_with(" f1")).expect("f1 in .dynsym");
    assert!(f1.contains("WEAK") && f1.contains(" UND "), "{f1}");
    let dis = f.stdout("powerpc64-linux-gnu-objdump", &["-d", "c.so"]);
    let caller = dis.split_once("<.caller>:").expect(".caller").1;
    let call = caller.lines().find(|l| l.contains("\tbl ")).expect("bl");
    assert!(call.contains("plt_call.f1") || call.contains("f1@plt"), "{call}");
}

/// Gold PR 17954: on ppc64 (ELFv1) `--gc-sections` removed a hidden
/// function, and applying `.debug_info` relocations against its `.opd`
/// symbol failed with "hidden symbol is not defined locally". The link
/// must succeed, resolving the debug reference to zero.
#[test]
fn pr_17954_ppc64_gc_hidden_opd_symbol_in_debug() {
    let Some(f) = Fixture::new(&["powerpc64-linux-gnu-as"]) else { return };
    f.gas(
        "powerpc64-linux-gnu-as",
        "h",
        "\t.section .text.hf,\"ax\",@progbits\n\t.section .opd,\"aw\"\n\t.align 3\n\t.globl hf\n\t.hidden hf\n\
         hf:\t.quad .L.hf,.TOC.@tocbase,0\n\t.section .text.hf,\"ax\",@progbits\n\t.type hf,@function\n\
         .L.hf:\n\tblr\n\t.size hf,.-.L.hf\n\t.section .text.keep,\"ax\",@progbits\n\t.section .opd,\"aw\"\n\
         \t.align 3\n\t.globl keep\nkeep:\t.quad .L.keep,.TOC.@tocbase,0\n\t.section .text.keep,\"ax\",@progbits\n\
         \t.type keep,@function\n.L.keep:\n\tblr\n\t.section .debug_info,\"\",@progbits\n\t.quad hf\n\
         \t.quad .L.hf\n\t.quad keep\n",
        &["-a64"],
    );
    let out = f.bfd(&["-shared", "--gc-sections", "-o", "h.so", "h.o"]);
    no_crash(&out, "--gc-sections with debug references to a removed hidden function");
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(!f.readelf(&["-s"], "h.so").contains(" hf"), "hf was not garbage collected");
    let keep = f.symbol("h.so", "keep").expect("keep");
    let mut expected = vec![0; 16];
    expected.extend(keep.to_be_bytes());
    assert_eq!(f.section_bytes("h.so", ".debug_info"), expected);
}

/// Gold PR 18085 (duplicate of 18010): on ppc64 `-O2` tail-merged
/// ".cfi_startproc" into "\t.cfi_startproc" in `.rodata.str1.8`, leaving
/// it at an odd offset, and the DS-form `ld 6,.LC121@toc@l(9)` reported a
/// relocation overflow. The link must succeed with the string 8-aligned.
#[test]
fn pr_18085_ppc64_merged_string_ds_reloc() {
    let Some(f) = Fixture::new(&["powerpc64-linux-gnu-as"]) else { return };
    f.gas(
        "powerpc64-linux-gnu-as",
        "t1",
        "\tld 6,.LC121@toc@l(9)\n\t.section .rodata.str1.8,\"aMS\",@progbits,1\n\t.align 3\n\
         .LC121:\n\t.string \".cfi_startproc\"\n",
        &["-a64"],
    );
    f.gas(
        "powerpc64-linux-gnu-as",
        "t2",
        "\t.section .rodata.str1.8,\"aMS\",@progbits,1\n\t.align 3\n\t.string \"\\t.cfi_startproc\"\n",
        &["-a64"],
    );
    f.gold_ok(&["-shared", "-O2", "-o", "t.so", "t1.o", "t2.o"]);
    let (addr, _, _) = f.section("t.so", ".rodata").expect(".rodata");
    let bytes = f.section_bytes("t.so", ".rodata");
    let at = bytes.windows(15).position(|w| w == b".cfi_startproc\0").expect("string") as u64;
    assert_eq!((addr + at) % 8, 0, "string at {:#x} is misaligned", addr + at);
    // The DS-form displacement (low half of .LC121 - .TOC.) must keep the
    // two low bits clear, or the `ld` reads from the wrong address.
    let insn = &f.section_bytes("t.so", ".text")[..4];
    let disp = i16::from_be_bytes([insn[2], insn[3]]);
    assert_eq!(disp & 3, 0, "misaligned DS displacement {disp:#x}");
}

/// Gold PR 18147: with `--unresolved-symbols=ignore-all`, gold still
/// reported "relocation overflow" for a ppc64 `bl` to the undefined
/// function. A branch to an ignored undefined symbol must not be an
/// error.
#[test]
fn pr_18147_ignored_undefined_branch_no_overflow() {
    let Some(f) = Fixture::new(&["powerpc64le-linux-gnu-gcc"]) else { return };
    f.cc("powerpc64le-linux-gnu-gcc", "foo.c", "void f2(void);\nvoid f1() { f2(); }\n", &["-O2"]);
    let out = f.gold(&["-o", "foo", "foo.o", "--unresolved-symbols=ignore-all"]);
    let text = stderr(&out);
    assert!(out.status.success(), "{text}");
    assert!(!text.contains("overflow") && !text.contains("undefined"), "{text}");
}
