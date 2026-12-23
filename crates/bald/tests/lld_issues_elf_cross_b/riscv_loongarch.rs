//! RISC-V and LoongArch issues: e_flags, relaxation and emitted relocations.

use crate::support::{Case, disassemble, section, section_bytes, stderr, symbol_value, view};

/// LLD #143023: RISC-V float ABIs are checked for relocatable inputs only.
/// GNU ld also rejects a soft-float shared library linked into a
/// double-float output ("can't link soft-float modules with double-float
/// modules").
#[test]
fn lld_143023_riscv_float_abi_of_shared_library_is_checked() {
    let Some(c) = Case::new(&["llvm-mc"]) else { return };
    let bar = ".globl bar\n.type bar,@function\nbar: ret\n";
    let Some(bar) = c.mc("riscv64", "bar.s", bar, &["-mattr=+d", "-target-abi=lp64"]) else { return };
    let Some(foo) = c.mc("riscv64", "foo.s", ".globl _start\n_start: call bar\n", &["-mattr=+d", "-target-abi=lp64d"])
    else {
        return;
    };
    let library = c.link_ok("libbar.so", &["-shared"], &[&bar]);
    let result = c.link(&["-o", "out"], &[&foo, &library]);
    assert!(!result.status.success(), "a soft-float library linked into a double-float executable");
}

/// LLD #149583: after `call _start` relaxes from 8 to 4 bytes,
/// `.equ x, _start + 4` (the end of the call) must stay at `_start + 4` as
/// in GNU ld; LLD moves it back to `_start`.
#[test]
fn lld_149583_symbol_at_end_of_relaxed_call_keeps_its_offset() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = ".text\n.global _start\n_start:\n  call _start\n  .equ x, _start + 4\n  .equ y, _start + 1\n";
    let Some(object) = c.mc("riscv32", "bug.s", source, &["-mattr=+relax"]) else { return };
    let out = c.link_ok("out", &[], &[&object]);
    assert_eq!(section(&out, ".text").unwrap().size, 4, "the call relaxes to a jal");
    let start = symbol_value(&out, "_start");
    assert_eq!(symbol_value(&out, "x"), start + 4);
    assert_eq!(symbol_value(&out, "y"), start + 1);
}

/// LLD #203471: an undefined symbol marked `.variant_cc` and resolved by a
/// plain shared-library definition keeps STO_RISCV_VARIANT_CC in .dynsym,
/// and the output gets DT_RISCV_VARIANT_CC.
#[test]
fn lld_203471_variant_cc_reference_resolved_by_plain_dso() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let Some(main) =
        c.mc("riscv64", "main.s", ".text\n.globl main\n.type main, @function\nmain:\n  call target\n  ret\n", &[])
    else {
        return;
    };
    let decl = ".text\n.globl target\n.type target, @function\n.variant_cc target\n";
    let Some(decl) = c.mc("riscv64", "decl.s", decl, &[]) else { return };
    let Some(provider) =
        c.mc("riscv64", "provider.s", ".text\n.globl target\n.type target, @function\ntarget:\n  ret\n", &[])
    else {
        return;
    };
    let library = c.link_ok("libprovider.so", &["-shared"], &[&provider]);
    let out = c.link_ok("out.so", &["-shared"], &[&main, &decl, &library]);
    let dynsym = view("llvm-readelf", &["--dyn-syms", "-W"], &out);
    assert!(dynsym.lines().any(|line| line.ends_with(" target") && line.contains("VARIANT_CC")), "{dynsym}");
    let dynamic = view("llvm-readelf", &["-dW"], &out);
    assert!(dynamic.contains("RISCV_VARIANT_CC"), "{dynamic}");
}

/// LLD #206318: with --emit-relocs --no-relax, an effective R_LARCH_ALIGN
/// (whose nop is removed) shifted the emitted relocations of the following
/// instructions; each must stay on its instruction.
#[test]
fn lld_206318_loongarch_emitted_relocations_follow_removed_alignment() {
    let Some(c) = Case::new(&["clang", "llvm-readelf"]) else { return };
    let source = ".text\n.globl _start\n.type _start, @function\n_start:\n\t.reloc ., R_LARCH_ALIGN, 0x4\n\tnop\n\
                  \tla.pcrel $a0, $t0, 1f\n\tjirl $zero, $a0, 0\n1:\n\tli.d $a7, 93\n\tli.d $a0, 0\n\tsyscall 0\n\
                  .size _start, .-_start\n";
    let Some(object) = c.clang("loongarch64-unknown-linux-gnu", "repro.s", source, &[]) else { return };
    let out = c.link_ok("out", &["--emit-relocs", "--no-relax"], &[&object]);
    let text = section(&out, ".text").unwrap();
    let bytes = std::fs::read(&out).unwrap();
    let word = |address: u64| {
        let at = (text.offset + address - text.addr) as usize;
        u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
    };
    let relocations = view("llvm-readelf", &["-rW"], &out);
    let mut seen = 0;
    for line in relocations.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let Some(&kind) = fields.get(2) else { continue };
        let Ok(offset) = u64::from_str_radix(fields[0], 16) else { continue };
        // (relocation, opcode mask, opcode): pcalau12i, addi.d, lu32i.d, lu52i.d.
        let Some(&(_, mask, opcode)) = [
            ("R_LARCH_PCALA_HI20", 0xfe00_0000, 0x1a00_0000),
            ("R_LARCH_PCALA_LO12", 0xffc0_0000, 0x02c0_0000),
            ("R_LARCH_PCALA64_LO20", 0xfe00_0000, 0x1600_0000),
            ("R_LARCH_PCALA64_HI12", 0xffc0_0000, 0x0300_0000),
        ]
        .iter()
        .find(|(name, ..)| *name == kind) else {
            continue;
        };
        assert_eq!(word(offset) & mask, opcode, "{kind} at {offset:#x} is not on its instruction:\n{relocations}");
        seen += 1;
    }
    assert_eq!(seen, 4, "{relocations}");
}

/// LLD #229725: with --gc-sections, an unreferenced function whose
/// SHF_ALLOC-only `.gcc_except_table.<f>` points back at it (via the
/// RISC-V ADD/SUB pairs relaxation needs) must be discarded with its table,
/// as GNU ld does. LLD keeps it and reports its undefined references.
#[test]
fn lld_229725_except_table_does_not_keep_dead_function() {
    let Some(c) = Case::new(&["clang++", "llvm-readelf"]) else { return };
    let source = "extern void missing();\nextern \"C\" void _start() {}\n\
                  void dead(int c) {\n  try { if (c) throw c; } catch (int) { missing(); }\n}\n";
    let Some(object) =
        c.compile("clang++", &["--target=riscv64-linux-gnu"], "dead.cpp", source, &["-O2", "-ffunction-sections"])
    else {
        return;
    };
    let result = c.link(&["--gc-sections", "-e", "_start", "-o", "out"], &[&object]);
    assert!(result.status.success(), "{}", stderr(&result));
}

/// LLD #239161: a RISC-V TLS-LE sequence whose `lui`/`add` carry
/// R_RISCV_RELAX but whose `ld %tprel_lo` does not (`.option norelax`).
/// LLD deletes the `lui` and `add` and leaves the load on the stale `a0`
/// instead of `tp`.
#[test]
fn lld_239161_partial_riscv_tls_le_relaxation_keeps_tp() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-objdump"]) else { return };
    let source = ".section .text\n.globl ct_load\n.type ct_load,@function\n.option push\n.option relax\nct_load:\n\
                  \x20 lui a0, %tprel_hi(tvar)\n  add a0, a0, tp, %tprel_add(tvar)\n.option norelax\n\
                  \x20 ld a0, %tprel_lo(tvar)(a0)\n.option pop\n  ret\n.size ct_load, .-ct_load\n\
                  .section .tdata,\"awT\",@progbits\n.balign 8\n.globl tvar\n.type tvar,@tls_object\n\
                  tvar:\n  .dword 7\n.size tvar, .-tvar\n";
    let Some(object) = c.mc("riscv64", "selective.s", source, &["-mattr=+c"]) else { return };
    let out = c.link_ok("out", &["-e", "ct_load"], &[&object]);
    let code = disassemble(&out, "ct_load");
    assert!(code.contains("tp"), "ct_load no longer addresses through tp:\n{code}");
}

/// LLD #239812: a LoongArch TLS-LE sequence whose R_LARCH_RELAX precedes
/// the paired R_LARCH_TLS_LE_LO12_R. LLD deletes `lu12i.w`/`add.d` but
/// leaves `addi.d` on the stale `$a0` instead of `$tp`.
#[test]
fn lld_239812_loongarch_tls_le_relax_marker_before_its_relocation() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-objdump"]) else { return };
    let source = ".section .text.tls_addr,\"ax\",@progbits\n.globl tls_addr\n.type tls_addr,@function\ntls_addr:\n\
                  \x20 lu12i.w $a0, 0\n  add.d $a0, $a0, $tp\n  addi.d $a0, $a0, 0\n  ret\n.size tls_addr, .-tls_addr\n\
                  .reloc tls_addr + 0, R_LARCH_TLS_LE_HI20_R, tvar\n.reloc tls_addr + 0, R_LARCH_RELAX, 0\n\
                  .reloc tls_addr + 4, R_LARCH_TLS_LE_ADD_R, tvar\n.reloc tls_addr + 4, R_LARCH_RELAX, 0\n\
                  .reloc tls_addr + 8, R_LARCH_RELAX, 0\n.reloc tls_addr + 8, R_LARCH_TLS_LE_LO12_R, tvar\n\
                  .section .tbss,\"awT\",@nobits\n.globl tvar\n.type tvar,@tls_object\n.size tvar,8\ntvar:\n  .zero 8\n";
    let Some(object) = c.mc("loongarch64", "tlsle.s", source, &[]) else { return };
    let out = c.link_ok("out", &["-static", "-e", "tls_addr"], &[&object]);
    let code = disassemble(&out, "tls_addr");
    assert!(code.contains("$tp"), "tls_addr no longer addresses through $tp:\n{code}");
}

/// LLD #244738: `call rom_func` with `.set rom_func, 0x1000` (an `*ABS*`
/// relocation, symbol index 0) must reach 0x1000 from every call site; LLD
/// resolved it to PC + 0x1000.
#[test]
fn lld_244738_riscv_call_to_absolute_address() {
    let Some(c) = Case::new(&["clang", "llvm-objdump"]) else { return };
    let Some(object) =
        c.clang("riscv64-linux-gnu", "abs.s", ".set rom_func, 0x1000\ncall rom_func\ncall rom_func\n", &[])
    else {
        return;
    };
    let out = c.link_ok("out", &["-Ttext=0x20000", "-e", "0x20000"], &[&object]);
    let code = view("llvm-objdump", &["-d", "--no-show-raw-insn", "-j", ".text"], &out);
    // Relaxed, each call is a `jal` whose printed target is absolute.
    let targets: Vec<u64> = code
        .lines()
        .filter_map(|line| {
            let (_, instruction) = line.split_once(':')?;
            let mut fields = instruction.split(|c: char| c.is_whitespace() || c == ',').filter(|f| !f.is_empty());
            (fields.next()? == "jal").then_some(())?;
            u64::from_str_radix(fields.find(|f| f.starts_with("0x"))?.trim_start_matches("0x"), 16).ok()
        })
        .collect();
    assert_eq!(targets, [0x1000, 0x1000], "{code}");
}

/// GCC 14 on LoongArch puts some COMDAT functions' call-site tables in the
/// ungrouped `.gcc_except_table`, as `R_LARCH_{ADD,SUB}_ULEB128` label
/// differences into the function. When another object's copy wins, ld.lld
/// reports "relocation refers to a symbol in a discarded section"; GNU ld
/// and mold write zero into the dead records, and so does Bald in every
/// mode (CMake's LoongArch links need it). The same reference from data a
/// program reads stays an error.
#[test]
fn loongarch_except_table_label_differences_into_a_losing_comdat_copy() {
    let Some(c) = Case::new(&["llvm-mc"]) else { return };
    let comdat = ".section .text.f,\"axG\",@progbits,f,comdat\n.globl f\n.type f,@function\n\
                  f:\n.Lb:\n  nop\n.Le:\n  ret\n";
    let table = ".section .gcc_except_table,\"a\",@progbits\n.Lx:\n  .byte 0\n\
                 .reloc .Lx, R_LARCH_ADD_ULEB128, .Le\n.reloc .Lx, R_LARCH_SUB_ULEB128, .Lb\n";
    let start = ".text\n.globl _start\n_start:\n  bl f\n";
    let Some(winner) = c.mc("loongarch64", "a.s", &format!("{start}{comdat}"), &[]) else { return };
    let Some(loser) = c.mc("loongarch64", "b.s", &format!("{comdat}{table}"), &[]) else { return };
    let out = c.link_ok("out", &[], &[&winner, &loser]);
    assert_eq!(section_bytes(&out, ".gcc_except_table"), [0]);
    let data = ".section .data.ref,\"aw\",@progbits\n.Ly:\n  .byte 0\n\
                .reloc .Ly, R_LARCH_ADD_ULEB128, .Le\n.reloc .Ly, R_LARCH_SUB_ULEB128, .Lb\n";
    let Some(reader) = c.mc("loongarch64", "c.s", &format!("{comdat}{data}"), &[]) else { return };
    let result = c.link(&["-o", "bad"], &[&winner, &reader]);
    assert!(!result.status.success(), "a data reference into a discarded copy linked");
    assert!(stderr(&result).contains("discarded section"), "{}", stderr(&result));
}

/// LoongArch and RISC-V assemblers keep relaxation's temporary labels as
/// symbols. ld.lld copies them into `.symtab` (520k of a CMake link's 532k
/// locals); GNU ld, mold and Wild leave them out, and so does Bald in LLD
/// mode too, keeping the named locals.
#[test]
fn loongarch_relaxation_temporaries_stay_out_of_the_symbol_table() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = ".text\n.globl _start\n_start:\n  la.pcrel $a0, .Lkept\n.Lkept:\n  nop\nnamed:\n  ret\n";
    let Some(object) = c.mc("loongarch64", "t.s", source, &["-mattr=+relax"]) else { return };
    assert!(view("llvm-readelf", &["-sW"], &object).contains(".Lkept"), "the assembler dropped the label");
    let out = c.link_ok("out", &[], &[&object]);
    let symbols = view("llvm-readelf", &["-sW"], &out);
    assert!(!symbols.contains(".Lkept"), "{symbols}");
    assert!(symbols.contains(" named"), "{symbols}");
}

/// Relaxation lays out twice; the order is written once.
#[test]
fn a_relaxed_link_prints_its_symbol_order() {
    let Some(c) = Case::new(&["llvm-mc"]) else { return };
    let source = ".globl _start\n_start: call f\n.section .text.f,\"ax\"\nf: ret\n.section .text.g,\"ax\"\ng: ret\n\
                  .cg_profile f, g, 10\n";
    let Some(object) = c.mc("riscv64", "a.s", source, &["-mattr=+relax"]) else { return };
    for sort in ["--call-graph-profile-sort=hfsort", "--bp-compression-sort=function"] {
        let order = c.path(sort);
        c.link_ok("out", &[sort, &format!("--print-symbol-order={}", order.display())], &[&object]);
        assert!(order.exists(), "{sort}");
        if sort.contains("hfsort") {
            let order = std::fs::read_to_string(order).unwrap();
            assert_eq!(order.lines().filter(|name| !name.starts_with('$')).collect::<Vec<_>>(), ["f", "g"]);
        }
    }
}

/// The symbol of a PCREL_LO12 is the label of its AUIPC: `-x` keeps those
/// that emitted relocations name, as GNU ld and LLD do.
#[test]
fn emitted_low_parts_name_their_labels_under_discard_all() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = ".globl _start\n_start: nop\nlla a0, x\nother: ret\n.data\n.globl x\nx: .word 1\n";
    let Some(object) = c.mc("riscv64", "a.s", source, &["-mattr=-relax"]) else { return };
    let keep = c.write("keep", "_start\n");
    let retain = format!("--retain-symbols-file={}", keep.display());
    for option in ["-x", &retain] {
        let out = c.link_ok("out", &["-q", "--no-relax", option], &[&object]);
        let records = view("llvm-readelf", &["-rW"], &out);
        let low = records.lines().find(|line| line.contains("PCREL_LO12_I")).unwrap();
        assert!(low.contains(".Lpcrel_hi0 + 0"), "{option}: {low}");
        assert!(crate::support::symbol(&out, "other").is_none(), "{option}");
    }
}

/// So do the other parts of a TLS descriptor's sequence, with or without
/// `-x`: section + offset names no `R_RISCV_TLSDESC_HI20` to the next reader.
#[test]
fn emitted_tls_descriptor_parts_name_their_label() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = "nop\n.Ldesc: auipc a0, %tlsdesc_hi(x)\nld t0, %tlsdesc_load_lo(.Ldesc)(a0)\n\
                  addi a0, a0, %tlsdesc_add_lo(.Ldesc)\njalr t0, 0(t0), %tlsdesc_call(.Ldesc)\n\
                  .section .tbss,\"awT\",@nobits\n.globl x\nx: .zero 4\n";
    let Some(object) = c.mc("riscv64", "a.s", source, &["-mattr=-relax"]) else { return };
    for options in [&["-shared", "-q"][..], &["-shared", "-q", "-x"]] {
        let out = c.link_ok("out", options, &[&object]);
        let records = view("llvm-readelf", &["-rW"], &out);
        for part in ["TLSDESC_LOAD_LO12", "TLSDESC_ADD_LO12", "TLSDESC_CALL"] {
            let record = records.lines().find(|line| line.contains(part)).expect(part);
            assert!(record.contains(".Ldesc + 0"), "{options:?}: {record}");
        }
    }
}

/// The address of an undefined weak becomes `lui`, out of reach of 0 or in a
/// PIE: the emitted relocations are of that pair, not of an `auipc`.
#[test]
fn emitted_relocations_describe_an_undefined_weaks_lui() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = ".weak w\n.hidden w\n.globl _start\n_start: lla a0, w\n";
    for (target, options) in [("riscv64", &["-Ttext=0x90000000"][..]), ("riscv64", &["-pie"]), ("riscv32", &["-pie"])] {
        let Some(object) = c.mc(target, "a.s", source, &["-mattr=-relax"]) else { return };
        let out = c.link_ok("out", &[&["-q", "--no-relax"], options].concat(), &[&object]);
        let records = view("llvm-readelf", &["-rW"], &out);
        assert!(!records.contains("PCREL"), "{target} {options:?}: {records}");
        assert!(records.contains("R_RISCV_HI20") && records.contains("R_RISCV_LO12_I"), "{records}");
    }
}

/// `ld.lld -r -x` drops a group's signature symbol and writes 0; GNU ld and
/// LLD take such an object in another partial link.
#[test]
fn a_partial_link_takes_a_group_without_a_signature() {
    let Some(c) = Case::new(&["yaml2obj", "llvm-readelf"]) else { return };
    let yaml = "--- !ELF
FileHeader: {Class: ELFCLASS64, Data: ELFDATA2LSB, Type: ET_REL, Machine: EM_RISCV}
Sections:
  - Name: .group
    Type: SHT_GROUP
    Link: .symtab
    Info: 0
    Members: [{SectionOrType: GRP_COMDAT}, {SectionOrType: .text.f}]
  - {Name: .text.f, Type: SHT_PROGBITS, Flags: [SHF_ALLOC, SHF_EXECINSTR, SHF_GROUP], Content: \"67800000\"}
Symbols:
  - {Name: f, Section: .text.f, Binding: STB_GLOBAL}
";
    let (yaml, object) = (c.write("group.yaml", yaml), c.path("group.o"));
    let made = std::process::Command::new("yaml2obj").arg(&yaml).arg("-o").arg(&object).output().unwrap();
    assert!(made.status.success(), "{}", stderr(&made));
    let out = c.link_ok("out.o", &["-r"], &[&object]);
    let groups = view("llvm-readelf", &["-gW"], &out);
    assert!(groups.contains(".text.f"), "{groups}");
}

/// Code without compressed instructions keeps words and trap handlers four
/// byte aligned without a record of it. Beside compressed code, a call in it
/// that the final link makes two bytes long moved them by two (GNU ld and LLD).
#[test]
fn a_partial_link_keeps_uncompressed_code_aligned() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let compressed = c.mc("riscv64", "c.s", ".globl _start, g\n_start: call f\ng: ret\n", &["-mattr=+c,+relax"]);
    let plain = ".globl f\n.p2align 2\nf: tail g\n.p2align 2\nt: .word 0\n.data\n.quad t\n";
    let (Some(compressed), Some(plain)) = (compressed, c.mc("riscv64", "p.s", plain, &["-mattr=+relax"])) else {
        return;
    };
    let merged = c.link_ok("merged.o", &["-r"], &[&compressed, &plain]);
    let out = c.link_ok("out", &[], &[&merged]);
    let data = section_bytes(&out, ".data");
    assert_eq!(data[0] & 3, 0, "{data:x?}");
}

/// A label in an `.eh_frame` without records read as 0 where code takes its
/// address, to register the table.
#[test]
fn a_label_in_an_empty_eh_frame_has_an_address() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = "nop\n.data\n.quad begin\n.section .eh_frame,\"a\",@progbits\nbegin:\n";
    for triple in ["riscv64", "x86_64", "aarch64"] {
        let Some(object) = c.mc(triple, "a.s", source, &[]) else { continue };
        let out = c.link_ok("out", &["-e", "0"], &[&object]);
        let table = section(&out, ".eh_frame").unwrap();
        assert_ne!(table.addr, 0);
        assert_eq!(section_bytes(&out, ".data"), table.addr.to_le_bytes(), "{triple}");
    }
}

/// The room `--incremental` leaves for edits parted 32-bit code that runs on
/// from one section into the next, which then ran into zeros.
#[test]
fn incremental_riscv32_code_runs_on_into_the_next_section() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let code = ".section .text.a,\"ax\"\n.globl _start\n_start: li a0, 1\n\
                .section .text.b,\"ax\"\n.globl next\nnext: ret\n";
    for (triple, room) in [("riscv32", false), ("riscv64", false), ("riscv32", true)] {
        // Code that ends in a return keeps its room.
        let code = if room { code.replace("a0, 1\n", "a0, 1\nret\n") } else { code.to_owned() };
        let Some(object) = c.mc(triple, "a.s", &code, &[]) else { return };
        let out = c.link_ok("out", &["--incremental"], &[&object]);
        let length = if room { 8 } else { 4 };
        let apart = symbol_value(&out, "next") - symbol_value(&out, "_start");
        assert_eq!(apart != length, room, "{triple}: {apart}");
    }
}
