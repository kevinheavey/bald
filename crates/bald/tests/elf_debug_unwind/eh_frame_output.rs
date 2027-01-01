#![cfg(target_os = "linux")]
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, command_in, llvm_mc_file, scratch_dir};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn assemble(dir: &Path, name: &str, source: &str) -> PathBuf {
    llvm_mc_file(dir, "x86_64-linux-gnu", &[], name, format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n"))
}

fn link(dir: &Path, personality: &str, args: &[&str]) -> Output {
    Command::new(bald_as(dir, personality)).current_dir(dir).env("BALD_CACHE", "0").args(args).output().unwrap()
}

fn linked(dir: &Path, personality: &str, args: &[&str]) -> Output {
    let out = link(dir, personality, args);
    assert!(out.status.success(), "bald as {personality} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    out
}

/// `(pc_begin, pc_end)` of every FDE in the image's `.eh_frame`.
fn fdes(image: &Path) -> Vec<(u64, u64)> {
    let out = Command::new("readelf").arg("--debug-dump=frames").arg(image).checked_output();
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .filter(|line| line.contains(" FDE "))
        .filter_map(|line| {
            let (low, high) = line.split_once("pc=")?.1.split_once("..")?;
            Some((u64::from_str_radix(low.trim(), 16).ok()?, u64::from_str_radix(high.trim(), 16).ok()?))
        })
        .collect()
}

/// A CIE (code alignment 1, data alignment -8, return column 16) with
/// `augmentation`, `version` and FDE pointer encoding `encoding`, then one
/// FDE per `(pc_begin expression, range)` written with `directive`.
fn raw_eh_frame(version: u8, augmentation: &str, encoding: u8, directive: &str, fdes: &[(&str, u32)]) -> String {
    let mut text = format!(
        "\t.section .eh_frame,\"a\",@unwind\ncie:\t.long 1f-0f\n0:\t.long 0\n\t.byte {version}\n\
         \t.asciz \"{augmentation}\"\n\t.uleb128 1\n\t.sleb128 -8\n\t.byte 16\n\t.uleb128 1\n\
         \t.byte {encoding}\n\t.byte 0x0c,7,8,0x90,1\n\t.balign 8\n1:\n"
    );
    for (index, (pc, range)) in fdes.iter().enumerate() {
        text += &format!(
            "\t.long 3{index}f-2{index}f\n2{index}:\t.long 2{index}b-cie\n\t{directive} {pc}\n\t{directive} {range}\n\
             \t.uleb128 0\n\t.balign 4\n3{index}:\n"
        );
    }
    text
}

/// GNU ld 2.42 and 2.44 remove an FDE whose address range is zero (`f:
/// .cfi_startproc` / `.cfi_endproc` with no code) from the output `.eh_frame`;
/// only the non-empty FDEs remain.
#[test]
fn gnu_drops_zero_length_fdes() {
    let dir = scratch_dir();
    assemble(
        &dir,
        "z",
        ".text\n.globl _start\n_start:\n.cfi_startproc\nnop\n.cfi_endproc\n\
         .section .text.z,\"ax\",@progbits\nf:\n.cfi_startproc\n.cfi_endproc\n",
    );
    linked(&dir, "ld", &["z.o", "-o", "out", "--eh-frame-hdr"]);
    let records = fdes(&dir.join("out"));
    assert!(!records.is_empty());
    assert!(records.iter().all(|&(low, high)| high > low), "zero-length FDE kept: {records:x?}");
}

/// GNU ld 2.42 and 2.44 build `.eh_frame_hdr`'s table only as datarel|sdata4;
/// an FDE whose pc_begin is more than 2 GiB from the header fails the link
/// (".eh_frame_hdr entry overflow", "final link failed: bad value").
#[test]
fn gnu_refuses_eh_frame_hdr_entry_overflow() {
    let dir = scratch_dir();
    let source = format!(
        ".text\n.globl _start\n_start: ret\n.section .text.far,\"ax\",@progbits\nfar: ret\n{}",
        raw_eh_frame(1, "zR", 0x1c, ".quad", &[("_start-.", 1), ("far-.", 1)])
    );
    assemble(&dir, "far", &source);
    std::fs::write(
        dir.join("far.lds"),
        "SECTIONS { . = 0x400000; .text : { *(.text) } .eh_frame_hdr : { *(.eh_frame_hdr) } \
         .eh_frame : { *(.eh_frame) } . = 0x900000000; .far : { *(.text.far) } }\n",
    )
    .unwrap();
    let out = link(&dir, "ld", &["far.o", "-o", "out", "--eh-frame-hdr", "-T", "far.lds"]);
    assert!(!out.status.success(), "GNU ld refuses an .eh_frame_hdr entry beyond sdata4");
}

/// When GNU ld 2.42/2.44 cannot parse an input `.eh_frame` (an unknown
/// augmentation character, a CIE version other than 1 or 3) it keeps the
/// section as is and warns "error in x.o(.eh_frame); no .eh_frame_hdr table
/// will be created".
#[test]
fn gnu_warns_when_eh_frame_cannot_be_parsed() {
    let dir = scratch_dir();
    let source = format!(
        ".text\n.globl _start\n_start: ret\nf: ret\n{}",
        raw_eh_frame(1, "zRX", 0x1b, ".long", &[("_start-.", 1), ("f-.", 1)])
    );
    assemble(&dir, "x", &source);
    let out = linked(&dir, "ld", &["x.o", "-o", "out", "--eh-frame-hdr"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("no .eh_frame_hdr table will be created"), "no warning: {stderr}");
}

/// No unwinder reads past a zero length, which `ld.lld -r` leaves before the records if crtend.o is not the last input. GNU ld
/// 2.42 warns and copies such a section, which hides the records of later files, too. Bald drops only the records after the
/// zero, and warns once. LLD refuses the file (`eh_frame.rs`). Zeros at the end hide nothing.
#[test]
fn gnu_warns_once_about_records_after_a_zero_length() {
    let dir = scratch_dir();
    let object = |name: &str, before: &str, after: &str| {
        let records = raw_eh_frame(1, "zR", 0x1b, ".long", &[(&format!("{name}-."), 1)]);
        let records = records.replace("@unwind\n", &format!("@unwind\n{before}"));
        assemble(&dir, name, &format!(".text\n.globl {name}\n{name}: ret\n{records}{after}"));
    };
    object("hidden", ".long 0\n", "");
    object("second", ".long 0\n", "");
    object("_start", "", ".long 0,0\n");
    let warning = "hidden.o(.eh_frame): ignoring the records after a zero length";
    for (inputs, warnings, records) in
        [(&["hidden.o", "second.o", "_start.o"][..], 1, 1), (&["_start.o", "hidden.o"], 1, 1), (&["_start.o"], 0, 1)]
    {
        let out = linked(&dir, "ld", &[inputs, &["-o", "out", "--eh-frame-hdr"]].concat());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(stderr.matches("after a zero length").count(), warnings, "{inputs:?}: {stderr}");
        assert_eq!(stderr.contains(warning), warnings == 1, "{inputs:?}: {stderr}");
        assert_eq!(fdes(&dir.join("out")).len(), records, "{inputs:?}");
    }
}

/// LLD 23 (`EhReader::getFdeEncoding`) scans the augmentation string only up to
/// 'R' and returns its encoding, so letters after it are never examined: "zRX"
/// links (only "zXR" is "unknown .eh_frame augmentation string").
#[test]
fn lld_ignores_augmentation_after_r() {
    let dir = scratch_dir();
    let source = format!(
        ".text\n.globl _start\n_start: ret\nf: ret\n{}",
        raw_eh_frame(1, "zRX", 0x1b, ".long", &[("_start-.", 1), ("f-.", 1)])
    );
    assemble(&dir, "x", &source);
    linked(&dir, "ld.lld", &["x.o", "-o", "out", "--eh-frame-hdr"]);
}

/// The scanner and the absolute-to-relative converter must agree on a
/// ten-byte SLEB128 spelling of -8. Its final 0x7f is sign extension.
#[test]
fn gnu_pie_converts_an_absolute_fde_after_padded_signed_alignment() {
    let dir = scratch_dir();
    assemble(
        &dir,
        "padded",
        r#".text
        .globl _start
        _start: ret
        .section .eh_frame,"a",@unwind
        cie: .long 1f-0f
        0: .long 0
        .byte 4
        .asciz "zR"
        .byte 8,0,1
        .byte 0xf8,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0x7f
        .byte 16,1,0
        .balign 8
        1: .long 3f-2f
        2: .long 2b-cie
        .quad _start,1
        .byte 0
        .balign 8
        3:"#,
    );
    linked(&dir, "ld", &["padded.o", "-pie", "--no-dynamic-linker", "--eh-frame-hdr", "-o", "out"]);
    let image = dir.join("out");
    let start = bald_test_support_base::elf_tools::sym_addr(&image, "_start");
    assert_eq!(fdes(&image), [(start, start + 1)]);
}

/// GNU ld 2.42 and 2.44 refuse an absolute 4-byte FDE pc_begin (`R_X86_64_32`,
/// CIE encoding sdata4) in a shared library or PIE: "relocation R_X86_64_32
/// against symbol `_start' can not be used when making a shared object;
/// recompile with -fPIC". Only word-sized absolute pointers (`R_X86_64_64`) get
/// its PC-relative rewrite.
#[test]
fn gnu_refuses_absolute_32bit_fde_pointer_in_shared_object() {
    let dir = scratch_dir();
    let source = format!(
        ".text\n.globl _start\n_start: ret\nf: ret\n{}",
        raw_eh_frame(1, "zR", 0x0b, ".long", &[("_start", 1), ("f", 1)])
    );
    assemble(&dir, "a", &source);
    let out = link(&dir, "ld", &["a.o", "-shared", "-o", "out.so"]);
    assert!(!out.status.success(), "GNU ld refuses R_X86_64_32 in .eh_frame of a shared object");
}

/// GNU ld 2.42 and 2.44 sort the header rows and fail when an FDE starts inside
/// the previous one's range: ".eh_frame_hdr refers to overlapping FDEs", "final
/// link failed: bad value".
#[test]
fn gnu_refuses_partially_overlapping_fdes() {
    for target in ["_start", "local"] {
        let dir = scratch_dir();
        let first = format!("{target}-.");
        let second = format!("{target}+2-.");
        let source = format!(
            ".text\n.globl _start\n_start:\nlocal: .fill 8,1,0x90\n{}",
            raw_eh_frame(1, "zR", 0x1b, ".long", &[(&first, 4), (&second, 4)])
        );
        assemble(&dir, "o", &source);
        let out = link(&dir, "ld", &["o.o", "-o", "out", "--eh-frame-hdr"]);
        assert!(!out.status.success(), "GNU ld refuses overlapping FDEs naming {target}");
    }
}

/// An incremental link, the default with debug information, makes the header a
/// static link's driver does not ask for. Unwind records it cannot index,
/// which GNU ld and LLD then do not check, must not fail the link.
#[test]
fn an_unasked_header_refuses_no_unwind_records() {
    let dir = scratch_dir();
    let code = ".text\n.globl _start\n_start: .fill 8,1,0x90\n";
    let overlapping = raw_eh_frame(1, "zR", 0x1b, ".long", &[("_start-.", 8), ("_start+2-.", 4)]);
    let unknown = raw_eh_frame(1, "eh", 0, ".quad", &[("_start", 8)]);
    for (name, records, kept) in [("overlapping", overlapping, 2), ("unknown", unknown, 1)] {
        assemble(&dir, name, &format!("{code}{records}"));
        let object = format!("{name}.o");
        for personality in ["ld", "ld.lld"] {
            let out = linked(&dir, personality, &["--incremental", &object, "-o", "out"]);
            assert!(out.stderr.is_empty(), "{personality} {name}: {}", String::from_utf8_lossy(&out.stderr));
            let frames = Command::new("readelf").arg("--debug-dump=frames").arg(dir.join("out")).checked_output();
            let found = String::from_utf8_lossy(&frames.stdout).matches(" FDE ").count();
            assert_eq!(found, kept, "{personality} {name}");
        }
    }
    let out = link(&dir, "ld", &["--incremental", "--eh-frame-hdr", "overlapping.o", "-o", "out"]);
    assert!(!out.status.success(), "GNU ld refuses overlapping FDEs when asked for the header");
}

#[test]
fn icf_compares_pc_offsets_and_cie_bytes_but_ignores_fde_padding() {
    use bald_test_support_base::elf_tools::{read_at_va, sym_addr};
    let dir = scratch_dir();
    assemble(&dir, "main", ".text\n.globl _start\n_start: ret\n.data\n.globl probes\nprobes: .quad a,b,c,d,e\n");
    // All five functions have identical code. Changing only the PC offset,
    // a CIE rule or an FDE rule must keep a distinct copy. Extra trailing
    // DW_CFA_nop bytes may change the record length without changing a rule.
    for (name, pc, rule, tail) in
        [("a", 0, 8, ""), ("b", 0, 8, ".zero 8"), ("c", 1, 8, ""), ("d", 0, 16, ""), ("e", 0, 8, ".byte 0x0e,16")]
    {
        let frame = raw_eh_frame(1, "zR", 0x1b, ".long", &[(&format!("{name}+{pc}-."), 4)])
            .replace("0x0c,7,8", &format!("0x0c,7,{rule}"))
            .replace("\t.balign 4", &format!("\t{tail}\n\t.balign 4"));
        let source = format!(
            ".section .text.{name},\"ax\",@progbits\n.globl {name}\n.type {name},@function\n\
             {name}: .fill 7,1,0x90\nret\n.size {name},.-{name}\n{frame}"
        );
        assemble(&dir, name, &source);
    }
    for driver in ["ld", "ld.lld"] {
        linked(&dir, driver, &["--icf=all", "main.o", "a.o", "b.o", "c.o", "d.o", "e.o", "-o", "out"]);
        let image = dir.join("out");
        let bytes = read_at_va(&image, sym_addr(&image, "probes"), 40);
        let pointers: Vec<_> = bytes.as_chunks::<8>().0.iter().map(|bytes| u64::from_le_bytes(*bytes)).collect();
        assert_eq!(pointers[0], pointers[1], "{driver} kept padding in fold identity");
        let mut distinct = pointers;
        distinct.sort_unstable();
        distinct.dedup();
        assert_eq!(distinct.len(), 4, "{driver} folded different unwind rules");
    }
}

#[test]
fn icf_reuse_does_not_carry_folds_across_personalities() {
    let dir = scratch_dir();
    let mut source =
        String::from(".section .text._start,\"ax\",@progbits\n.globl _start\n_start: call f1\ncall f3\nret\n");
    for (name, byte) in [("f1", 1), ("f3", 1)] {
        source += &format!(
            ".section .text.{name},\"ax\",@progbits\n.globl {name}\n.type {name},@function\n{name}:\n\
             .cfi_startproc\n.cfi_personality 0x9b, DW.ref.p\n.cfi_lsda 0x1b, .LA{name}\nret\n.cfi_endproc\n\
             .size {name}, .-{name}\n.section .gcc_except_table.{name},\"a\",@progbits\n.LA{name}: .byte 0xff,0xff,1,{byte}\n"
        );
    }
    source += ".section .text.p,\"ax\",@progbits\np: ret\n.hidden DW.ref.p\n.weak DW.ref.p\n\
               .section .data.rel.local.DW.ref.p,\"awG\",@progbits,DW.ref.p,comdat\nDW.ref.p: .quad p\n";
    assemble(&dir, "l", &source);
    let run = |personality: &str| {
        let out = command_in(bald_as(&dir, personality), &dir)
            .env_remove("BALD_CACHE")
            .args(["l.o", "-o", "out", "--icf=all", "--print-icf-sections"])
            .checked_output();
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
    };
    assert!(run("ld").contains("removing identical section"), "GNU mode folds f3 into f1");
    let lld = run("ld.lld");
    assert!(!lld.contains("removing identical section"), "ld.lld mode folds an LSDA section after a GNU link: {lld}");
}

/// GNU ld 2.42 and 2.44 build `.eh_frame_hdr` only for the output section named
/// `.eh_frame`; when a script collects the input `.eh_frame` sections into
/// another name (`.myeh : { *(.eh_frame) }`) the `.eh_frame_hdr` statement
/// stays empty and is removed, and no `PT_GNU_EH_FRAME` is written. LLD 23
/// writes the header regardless.
#[test]
fn gnu_writes_no_eh_frame_hdr_for_a_renamed_eh_frame() {
    let dir = scratch_dir();
    assemble(
        &dir,
        "r",
        ".text\n.globl _start\n_start:\n.cfi_startproc\nret\n.cfi_endproc\n\
         f:\n.cfi_startproc\nret\n.cfi_endproc\n",
    );
    std::fs::write(
        dir.join("r.lds"),
        "SECTIONS { . = 0x400000; .text : { *(.text*) } .eh_frame_hdr : { *(.eh_frame_hdr) } \
         .myeh : { *(.eh_frame) } }\n",
    )
    .unwrap();
    linked(&dir, "ld", &["r.o", "-T", "r.lds", "--eh-frame-hdr", "-o", "out"]);
    let out = Command::new("readelf").args(["-S", "-l", "-W"]).arg(dir.join("out")).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(!text.contains(".eh_frame_hdr") && !text.contains("GNU_EH_FRAME"), "{text}");
    // An explicit description that retains the output name still gets a
    // header; merely claiming the input is not the same as renaming it.
    let script = std::fs::read_to_string(dir.join("r.lds")).unwrap().replace(".myeh :", ".eh_frame :");
    std::fs::write(dir.join("r.lds"), script).unwrap();
    linked(&dir, "ld", &["r.o", "-T", "r.lds", "--eh-frame-hdr", "-o", "same"]);
    let out = Command::new("readelf").args(["-S", "-l", "-W"]).arg(dir.join("same")).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains(".eh_frame_hdr") && text.contains("GNU_EH_FRAME"), "{text}");
}

/// GNU ld 2.42 and 2.44 never keep a code section alive because `.eh_frame`
/// refers to it (`bfd_elf_gc_sections`: "Don't keep code sections referenced by
/// .eh_frame"), whatever the relocation's symbol: an unreferenced global `f`
/// whose FDE's pc_begin names `f` itself (not the section symbol) is collected.
/// LLD 23 collects it too.
#[test]
fn gnu_gc_does_not_root_functions_named_by_fdes() {
    let dir = scratch_dir();
    let source = format!(
        ".section .text._start,\"ax\",@progbits\n.globl _start\n_start: ret\n\
         .section .text.f,\"ax\",@progbits\n.globl f\nf: call missing\nret\n{}",
        raw_eh_frame(1, "zR", 0x1b, ".long", &[("f-.", 6)])
    );
    assemble(&dir, "g", &source);
    linked(&dir, "ld", &["g.o", "-o", "out", "--gc-sections"]);
}

#[test]
fn gnu_overlap_validation_includes_local_section_symbol_ranges() {
    let dir = scratch_dir();
    let source = format!(
        ".text\n.globl _start\n_start: .fill 8,1,0x90\n{}",
        raw_eh_frame(1, "zR", 0x1b, ".long", &[(".text-.", 4), (".text+2-.", 4)])
    );
    assemble(&dir, "a", &source);
    let out = link(&dir, "ld", &["a.o", "-o", "out", "--eh-frame-hdr"]);
    assert!(!out.status.success(), "GNU also refuses overlapping local-symbol FDE ranges");
    linked(&dir, "ld.lld", &["a.o", "-o", "out.lld", "--eh-frame-hdr"]);
}

#[test]
fn gnu_zero_range_pruning_preserves_riscv_relocation_computed_ranges() {
    let dir = scratch_dir();
    let frames = raw_eh_frame(1, "zR", 0x1b, ".long", &[("_start-.", 0)]).replace("@unwind", "@progbits").replace(
        "\t.long 0\n\t.uleb128 0",
        "\t.long 0\n\t.reloc .-4, R_RISCV_ADD32, .Lend\n\t.reloc .-4, R_RISCV_SUB32, _start\n\t.uleb128 0",
    );
    std::fs::write(dir.join("r.s"), format!(".text\n.globl _start\n_start: ret\n.Lend:\n{frames}")).unwrap();
    command_in("llvm-mc", &dir)
        .args(["-filetype=obj", "-triple", "riscv64-linux-gnu", "r.s", "-o", "r.o"])
        .checked_output();
    let relocations = Command::new("readelf").args(["-rW", "r.o"]).current_dir(&dir).output().unwrap();
    assert!(String::from_utf8_lossy(&relocations.stdout).contains("R_RISCV_ADD32"));
    linked(&dir, "ld", &["r.o", "-o", "out", "--eh-frame-hdr"]);
    assert_eq!(fdes(&dir.join("out")).len(), 1, "relocated nonempty range must remain");
}

/// LLD 23's ICF folds empty sections too: clang's `-ffunction-sections` body of
/// `void e(void){ __builtin_unreachable(); }` is an empty `.text.e` with a
/// zero-length FDE, and LLD folds every such section into the object's empty
/// `.text`, dropping their FDEs.
#[test]
fn lld_icf_folds_empty_function_sections() {
    let dir = scratch_dir();
    assemble(
        &dir,
        "e",
        ".text\n.section .text._start,\"ax\",@progbits\n.globl _start\n_start:\n.cfi_startproc\nret\n.cfi_endproc\n\
         .section .text.e0,\"ax\",@progbits\n.globl e0\ne0:\n.cfi_startproc\n.cfi_endproc\n\
         .section .text.e1,\"ax\",@progbits\n.globl e1\ne1:\n.cfi_startproc\n.cfi_endproc\n",
    );
    let out = linked(&dir, "ld.lld", &["e.o", "-o", "out", "--icf=all", "--print-icf-sections"]);
    let report = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    assert!(report.contains("(.text.e1)"), "empty sections are not folded: {report:?}");
}

/// Keep every .eh_frame input from the same object. The first is stored
/// inline during parallel classification and later ones use the overflow list.
#[test]
fn unwind_inputs_keep_section_order_in_both_binners() {
    let dir = scratch_dir();
    let mut source = String::from(".text\n.globl _start\n_start: .fill 12,1,0x90\n");
    for (i, start) in [7, 0, 3].into_iter().enumerate() {
        let fde = raw_eh_frame(1, "zR", 0x1b, ".long", &[(&format!("_start+{start}-."), i as u32 + 1)]);
        source.push_str(&fde.replace("@unwind", &format!("@unwind,unique,{i}")).replace("cie", &format!("cie{i}")));
    }
    assemble(&dir, "frames", &source);
    let mut extra = String::new();
    for i in 0..8192 {
        use std::fmt::Write as _;
        writeln!(extra, ".section .rodata.extra{i},\"a\",@progbits").unwrap();
    }
    assemble(&dir, "many", &extra);
    for args in
        [&["frames.o", "--eh-frame-hdr", "-o", "out"][..], &["frames.o", "many.o", "--eh-frame-hdr", "-o", "out"]]
    {
        linked(&dir, "ld.lld", args);
        let records = fdes(&dir.join("out"));
        assert_eq!(records.len(), 3);
        let base = records[1].0;
        assert_eq!(records, [(base + 7, base + 8), (base, base + 2), (base + 3, base + 6)]);
    }
}

/// These functions have identical code. Their two unwind programs must
/// produce two groups even after GC removes most of the input FDEs.
#[test]
fn local_pc_frames_distinguish_unwind_programs_during_folding() {
    use std::fmt::Write as _;
    let dir = scratch_dir();
    let mut source = String::from(".text\n.globl _start\n_start: call fn3\ncall fn0\ncall fn1\ncall fn2\nret\n");
    for i in 0..24 {
        let cfa = if i % 2 == 0 { 8 } else { 16 };
        writeln!(
            source,
            ".section .text.fn{i},\"ax\",@progbits\n.globl fn{i}\n.type fn{i},@function\nfn{i}:\n\
             .cfi_startproc\n.cfi_def_cfa_offset {cfa}\nmov $1,%eax\nret\n.cfi_endproc"
        )
        .unwrap();
    }
    assemble(&dir, "groups", &source);
    for threads in ["--threads=1", "--threads=4"] {
        linked(&dir, "ld.lld", &["groups.o", "--gc-sections", "--icf=all", "--eh-frame-hdr", threads, "-o", "out"]);
        let image = dir.join("out");
        let address = |name| bald_test_support_base::elf_tools::sym_addr(&image, name);
        let (even, odd) = (address("fn0"), address("fn1"));
        assert_ne!(even, odd);
        assert_eq!(even, address("fn2"));
        assert_eq!(odd, address("fn3"));
        assert_eq!(fdes(&image), [(even, even + 6), (odd, odd + 6)]);
    }
}
