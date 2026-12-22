//! Empty partial-link CFI records use the same relocation-aware pruning as final GNU links.
#![cfg(target_os = "linux")]
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{available, readelf_stdout};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::skip_unless;
use std::path::{Path, PathBuf};
use std::process::Command;

fn assemble(t: &TestDir, triple: &str, source: &str) -> PathBuf {
    assemble_named(t, "input", triple, source)
}
fn assemble_named(t: &TestDir, name: &str, triple: &str, source: &str) -> PathBuf {
    let input = t.write(&format!("{name}.s"), source);
    let object = t.path(&format!("{name}.o"));
    Command::new("llvm-mc")
        .args(["-filetype=obj", "-triple", triple])
        .input_output(&input, &object)
        .checked_as("assemble partial CFI fixture");
    object
}
fn link(t: &TestDir, lld: bool, input: &Path, partial: bool, output: &Path) {
    let linker = bald_as(t.dir.path(), if lld { "ld.lld" } else { "ld" });
    let mut command = Command::new(linker);
    command.env("BALD_CACHE", "0").arg("--no-fork");
    if partial {
        command.arg("-r");
    } else {
        command.args(["-e", "_start", "--eh-frame-hdr"]);
    }
    command.arg(input).arg("-o").arg(output).checked_as("link partial CFI fixture");
}
fn records(image: &Path, kind: &str) -> usize {
    readelf_stdout(&["--debug-dump=frames"], image).lines().filter(|line| line.contains(kind)).count()
}

#[test]
fn partial_zero_fdes_follow_personality_and_keep_relinkable_cie_offsets() {
    skip_unless!(available("llvm-mc"));
    for triple in ["x86_64-linux-gnu", "aarch64-linux-gnu", "sparc64-linux-gnu"] {
        for all_empty in [false, true] {
            let t = TestDir::new();
            let source = format!(
                ".text\n.globl _start\n_start:\n.cfi_startproc\n{}\n.cfi_endproc\n.section .text.zero,\"ax\",@progbits\nzero:\n.cfi_startproc\n.cfi_endproc\nnop\n.section .note.GNU-stack,\"\",@progbits\n",
                if all_empty { "" } else { "nop" }
            );
            let object = assemble(&t, triple, &source);
            for lld in [false, true] {
                let partial = t.path("partial.o");
                link(&t, lld, &object, true, &partial);
                let expected = if lld { 2 } else { usize::from(!all_empty) };
                assert_eq!(records(&partial, " FDE "), expected, "{triple}/{all_empty}/{lld}");
                assert_eq!(records(&partial, " CIE"), usize::from(expected != 0));
                let final_image = t.path("final");
                link(&t, lld, &partial, false, &final_image);
                // A final link with `.eh_frame_hdr` drops empty FDEs in either mode:
                // LLD's header row could name one (gold PR 19735).
                let relinked = usize::from(!all_empty);
                assert_eq!(records(&final_image, " FDE "), relinked, "relinked {triple}/{all_empty}/{lld}");
            }
        }
    }
}

#[test]
fn partial_zero_pruning_preserves_relocation_computed_riscv_ranges() {
    let Some(t) = TestDir::with_tools_quiet(&["llvm-mc"]) else { return };
    let object = assemble(
        &t,
        "riscv64-linux-gnu",
        ".text\n.globl _start\n_start: ret\n.Lend:\n\
        .section .eh_frame,\"a\",@progbits\n.p2align 3\n.Lcie:\n.long .Lce-.Lcb\n.Lcb:\n.long 0\n\
        .byte 1\n.asciz \"zR\"\n.uleb128 1\n.sleb128 -8\n.byte 1\n.uleb128 1\n.byte 0x1b\n\
        .byte 0x0c,2,0\n.p2align 3\n.Lce:\n.long .Lfe-.Lfb\n.Lfb:\n.long .-.Lcie\n\
        .long _start-.\n.Lrange:\n.long 0\n.reloc .Lrange,R_RISCV_ADD32,.Lend\n\
        .reloc .Lrange,R_RISCV_SUB32,_start\n.uleb128 0\n.p2align 3\n.Lfe:\n",
    );
    let partial = t.path("partial.o");
    link(&t, false, &object, true, &partial);
    assert_eq!(records(&partial, " FDE "), 1);
    let relocs = readelf_stdout(&["-rW"], &partial);
    assert!(relocs.contains("R_RISCV_ADD32") && relocs.contains("R_RISCV_SUB32"));
    let final_image = t.path("final");
    link(&t, false, &partial, false, &final_image);
    assert_eq!(records(&final_image, " FDE "), 1);
}

#[test]
fn partial_cie_compaction_keeps_later_personality_relocations() {
    let Some(t) = TestDir::with_tools_quiet(&["llvm-mc"]) else { return };
    let object = assemble(
        &t,
        "x86_64-linux-gnu",
        ".text\nzero:\n.cfi_startproc\n.cfi_personality 0,p0\n.cfi_endproc\n\
        .section .text.live,\"ax\",@progbits\n.globl _start\n_start:\n.cfi_startproc\n.cfi_personality 0,p1\nnop\n.cfi_endproc\n\
        .section .text.personalities,\"ax\",@progbits\np0: ret\np1: ret\n",
    );
    let partial = t.path("partial.o");
    link(&t, false, &object, true, &partial);
    assert_eq!(records(&partial, " FDE "), 1);
    assert_eq!(records(&partial, " CIE"), 1);
    let final_image = t.path("final");
    link(&t, false, &partial, false, &final_image);
    assert_eq!(records(&final_image, " FDE "), 1);
}

#[test]
fn gnu_partial_preserves_opaque_zero_cfi_formats() {
    skip_unless!(available("llvm-mc"));
    for (wide, wide_fde, encoding, pointer, range) in [
        (true, true, 0x1b, ".long _start-.", ".long 0"),
        (false, true, 0x1b, ".long _start-.", ".long 0"),
        (false, false, 1, ".uleb128 0", ".uleb128 0"),
        (false, false, 9, ".sleb128 0", ".sleb128 0"),
    ] {
        let t = TestDir::new();
        let prefix = if wide { ".long -1\n.quad" } else { ".long" };
        let id = if wide { ".quad" } else { ".long" };
        let fde_prefix = if wide_fde { ".long -1\n.quad" } else { ".long" };
        let fde_id = if wide_fde { ".quad" } else { ".long" };
        let source = format!(
            ".text\n.globl _start\n_start:nop\n.section .eh_frame,\"a\",@progbits\n.p2align 3\n\
            .Lcie:\n{prefix} .Lce-.Lcb\n.Lcb:{id} 0\n.byte 1\n.asciz \"zR\"\n.uleb128 1\n.sleb128 -8\n.byte 16\n\
            .uleb128 1\n.byte {encoding}\n.p2align 3\n.Lce:\n{fde_prefix} .Lfe-.Lfb\n.Lfb:{fde_id} .-.Lcie\n\
            {pointer}\n{range}\n.uleb128 0\n.p2align 3\n.Lfe:\n"
        );
        let object = assemble(&t, "x86_64-linux-gnu", &source);
        let partial = t.path("partial.o");
        link(&t, false, &object, true, &partial);
        assert_eq!(records(&partial, " FDE "), 1, "{wide}/{encoding}");
        assert_eq!(records(&partial, " CIE"), 1, "{wide}/{encoding}");
    }
}

#[test]
fn gnu_partial_aligned_ranges_skip_pointer_padding() {
    skip_unless!(available("llvm-mc"));
    for padding in [false, true] {
        let t = TestDir::new();
        let align = if padding { ".p2align 2" } else { ".p2align 3" };
        let object = assemble(
            &t,
            "x86_64-linux-gnu",
            &format!(
                ".text\n.globl _start\n_start:nop\n\
            .section .eh_frame,\"a\",@progbits\n.p2align 3\n.Lcie:\n.long .Lce-.Lcb\n.Lcb:.long 0\n\
            .byte 1\n.asciz \"zR\"\n.uleb128 1\n.sleb128 -8\n.byte 16\n.uleb128 1\n.byte 0x50\n\
            {align}\n.Lce:\n.long .Lfe-.Lfb\n.Lfb:.long .-.Lcie\n.p2align 3\n.quad _start\n.quad 0\n\
            .uleb128 0\n.p2align 3\n.Lfe:\n"
            ),
        );
        let partial = t.path("partial.o");
        link(&t, false, &object, true, &partial);
        assert_eq!(records(&partial, " FDE "), 0, "padding={padding}");
        assert_eq!(records(&partial, " CIE"), 0, "padding={padding}");
    }
}

/// `ld.bfd -r` trims the last FDE's padding, so its `.eh_frame` (0x2c bytes,
/// align 8) is followed by four bytes of alignment fill. LLD-mode `-r` must
/// fold them into that FDE rather than leave a zero terminator mid-table.
#[test]
fn lld_partial_covers_eh_frame_alignment_gap_between_inputs() {
    skip_unless!(available("llvm-mc"));
    let t = TestDir::new();
    let trimmed = assemble_named(
        &t,
        "trimmed",
        "x86_64-linux-gnu",
        ".text\n.globl _start\n_start: nop\nret\n.Lend:\n\
        .section .eh_frame,\"a\",@progbits\n.p2align 3\n.Lcie:\n.long .Lce-.Lcb\n.Lcb:\n.long 0\n\
        .byte 1\n.asciz \"zR\"\n.uleb128 1\n.sleb128 -8\n.byte 16\n.uleb128 1\n.byte 0x1b\n\
        .byte 0x0c,7,8,0x90,1\n.p2align 3\n.Lce:\n.long .Lfe-.Lfb\n.Lfb:\n.long .-.Lcie\n\
        .long _start-.\n.long .Lend-_start\n.uleb128 0\n.byte 0,0,0\n.Lfe:\n",
    );
    let section = readelf_stdout(&["-SW"], &trimmed);
    assert!(section.lines().any(|line| line.contains(".eh_frame ") && line.contains(" 00002c ")), "{section}");
    let other = assemble_named(
        &t,
        "other",
        "x86_64-linux-gnu",
        ".text\n.globl other\nother:\n.cfi_startproc\nnop\nret\n.cfi_endproc\n",
    );
    let partial = t.path("partial.o");
    let linker = bald_as(t.dir.path(), "ld.lld");
    Command::new(linker)
        .env("BALD_CACHE", "0")
        .args(["--no-fork", "-r"])
        .args([&trimmed, &other])
        .arg("-o")
        .arg(&partial)
        .checked_as("partial link with an unpadded .eh_frame input");
    let frames = readelf_stdout(&["--debug-dump=frames"], &partial);
    assert!(!frames.contains("ZERO terminator"), "{frames}");
    assert_eq!(records(&partial, " FDE "), 2, "{frames}");
    for lld in [false, true] {
        let final_image = t.path(if lld { "final-lld" } else { "final-gnu" });
        link(&t, lld, &partial, false, &final_image);
        assert_eq!(records(&final_image, " FDE "), 2, "lld={lld}");
    }
}

/// The size of an object's `.eh_frame`, which is aligned to eight bytes.
fn table_size(image: &Path) -> u64 {
    let sections = readelf_stdout(&["-SW"], image);
    let line = sections.lines().find(|line| line.contains(" .eh_frame ")).unwrap();
    let fields: Vec<_> = line.split(" .eh_frame ").nth(1).unwrap().split_whitespace().collect();
    assert_eq!(fields.last(), Some(&"8"), "{line}");
    u64::from_str_radix(fields[3], 16).unwrap()
}

/// Dropping a COMDAT copy's FDE from the end of the table left it four bytes
/// short of its alignment. The next linker filled those with zeros, which end
/// the table: GNU ld does not edit RISC-V tables, so C++ throws aborted.
#[test]
fn partial_table_is_padded_to_its_alignment_by_its_last_record() {
    skip_unless!(available("llvm-mc"));
    for triple in ["riscv64-linux-gnu", "x86_64-linux-gnu", "aarch64-linux-gnu", "s390x-linux-gnu"] {
        let t = TestDir::new();
        let unit = |name: &str| {
            let source = format!(
                ".text\n.globl {name}\n{name}:\n.cfi_startproc\nnop\n.cfi_endproc\n\
                 .section .text.f,\"axG\",@progbits,f,comdat\n.weak f\nf:\n.cfi_startproc\nnop\n.cfi_endproc\n"
            );
            assemble_named(&t, name, triple, &source)
        };
        let (first, second) = (unit("a"), unit("b"));
        // The survivors of the second table: a CIE and one unpadded FDE.
        let merged = t.path("merged.o");
        let run = |lld: bool, inputs: &[&Path], output: &Path| {
            let mut command = Command::new(bald_as(t.dir.path(), if lld { "ld.lld" } else { "ld" }));
            command.env("BALD_CACHE", "0").args(["--no-fork", "-r"]).args(inputs).arg("-o").arg(output);
            command.checked_as("merge padded CFI fixture");
        };
        run(false, &[&first, &second], &merged);
        assert_eq!(table_size(&merged) % 8, 0, "{triple}");
        assert_eq!(records(&merged, " FDE "), 3, "{triple}");
        assert_eq!(records(&merged, "ZERO terminator"), 0, "{triple}");
    }
}

/// A CIE and one FDE whose length field is `length`, then `tail`.
fn table_source(length: u32, tail: &str) -> String {
    format!(
        ".text\n.long 0\n.section .eh_frame,\"a\",@progbits\n.p2align 3\n.long 16,0\n.byte 1\n.asciz \"zR\"\n\
         .byte 1,0x78,1,1,0x1b,0x0c,2,0\n.long {length},24\n.long .text-.\n.long 4\n.fill {},1,0\n{tail}",
        length - 12
    )
}

/// A table whose input size is short of its alignment is padded in both modes,
/// unless it ends in a terminator: that one ends the program's table.
#[test]
fn partial_table_padding_keeps_a_final_terminator() {
    let Some(t) = TestDir::with_tools_quiet(&["llvm-mc"]) else { return };
    for (name, length, tail, size, terminators) in [("short", 20, "", 0x30, 0), ("ended", 24, ".long 0\n", 0x34, 1)] {
        let object = assemble_named(&t, name, "x86_64-linux-gnu", &table_source(length, tail));
        for lld in [false, true] {
            let partial = t.path("partial.o");
            link(&t, lld, &object, true, &partial);
            assert_eq!(table_size(&partial), size, "{name}/{lld}");
            assert_eq!(records(&partial, "ZERO terminator"), terminators, "{name}/{lld}");
        }
    }
}

/// GNU mode dropped every terminator, so a `-r` link of crtend.o left GNU ld's
/// final link with an unended table: a static program that registers its
/// frames aborted on its first throw. GNU ld drops all but the last input's.
#[test]
fn partial_gnu_table_keeps_only_the_last_inputs_terminator() {
    let Some(t) = TestDir::with_tools_quiet(&["llvm-mc"]) else { return };
    let table = assemble_named(&t, "table", "x86_64-linux-gnu", &table_source(20, ""));
    let end = ".section .eh_frame,\"a\",@progbits\n.p2align 2\n.long 0\n";
    let end = assemble_named(&t, "end", "x86_64-linux-gnu", end);
    // Like crtn.o, which follows crtend.o and has no unwind table.
    let after = assemble_named(&t, "after", "x86_64-linux-gnu", ".text\nnop\n");
    let script = t.write("order.ld", "SECTIONS { .eh_frame : { *end.o(.eh_frame) *(.eh_frame) } }");
    let script = format!("-T{}", script.display());
    let cases: [(&[&Path], &[&str], usize); 5] = [
        (&[&end], &[], 1),
        (&[&table, &end, &after], &[], 1),
        (&[&table, &end, &after], &["--defsym=x=1"], 1),
        (&[&end, &table], &[], 0),
        // A script may move the last input's table before the others.
        (&[&table, &end], &[&script], 0),
    ];
    for (inputs, options, terminators) in cases {
        let partial = t.path("partial.o");
        let mut command = Command::new(bald_as(t.dir.path(), "ld"));
        command.env("BALD_CACHE", "0").args(["--no-fork", "-r"]).args(options).args(inputs).arg("-o").arg(&partial);
        command.checked_as("merge terminated CFI fixture");
        assert_eq!(records(&partial, "ZERO terminator"), terminators, "{inputs:?} {options:?}");
    }
}
