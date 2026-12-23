#![cfg(target_os = "linux")]
//! `--separate-debug-file` appends a `.gnu_debuglink` naming the new debug
//! file. An input's own `.gnu_debuglink` (from a `-r` link that also split
//! its debug info) stayed in front of it, so gdb loaded the stale file.
//! bfd's other debugging sections (`.line`, `.debug`) also stayed.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{available, readelf_stdout};
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_host_tools::skip_unless;
use std::path::Path;

#[test]
fn the_output_keeps_only_its_own_debuglink() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let a = t.obj("a.c", "int helper(int x) { return x + 1; }\n", &["-g"]);
    let b = t.object(
        "b.s",
        ".text\n.globl _start\n_start: ret\n.section .line,\"\",@progbits\n.byte 1\n.section .debugfoo,\"\",@progbits\n.byte 2\n");
    for personality in ["ld.bfd", "ld.lld"] {
        let partial = t.path("ab.o");
        uncached(bald_bfd_executable())
            .args(["-flavor", personality, "-r", "--separate-debug-file", "-o"])
            .arg(&partial)
            .args([&a, &b])
            .checked_output();
        let exe = t.path("prog");
        uncached(bald_bfd_executable())
            .args(["-flavor", personality, "--separate-debug-file", "-o"])
            .arg(&exe)
            .arg(&partial)
            .checked_output();
        let sections = readelf_stdout(&["-SW"], &exe);
        assert_eq!(sections.matches(".gnu_debuglink").count(), 1, "{personality}:\n{sections}");
        assert!(!sections.contains(" .line ") && !sections.contains(" .debugfoo "), "{personality}:\n{sections}");
        let link = readelf_stdout(&["-p", ".gnu_debuglink"], &exe);
        assert!(link.contains("prog.dbg"), "{link}");
    }
}

#[test]
fn parallel_and_serial_debug_files_match_across_unaligned_sections() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    // Two borrowed pieces and an odd-sized first section exercise writes
    // starting between page boundaries in a file over the mapping cutoff.
    let input = t.object(
        "large.s",
        ".text\n.globl _start\n_start: ret\n\
         .section .debug_first,\"\",@progbits\n.fill 16777223,1,93\n\
         .section .debug_last,\"\",@progbits\n.fill 1048569,1,41\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let link = |workers: &str| {
        let dir = t.path(workers);
        std::fs::create_dir(&dir).unwrap();
        let program = dir.join("prog");
        uncached(bald_bfd_executable())
            .args(["--build-id=sha1", "--separate-debug-file"])
            .arg(format!("--threads={workers}"))
            .arg("-o")
            .arg(&program)
            .arg(&input)
            .checked_output();
        let debug = std::fs::read(dir.join("prog.dbg")).unwrap();
        assert!(debug.len() > 17_000_000);
        (std::fs::read(program).unwrap(), debug)
    };
    let (serial, serial_debug) = link("1");
    let (parallel, parallel_debug) = link("8");
    assert_eq!(serial, parallel);
    assert!(serial_debug == parallel_debug);
}

/// Several workers write a large debug file as they write the program, one
/// worker splits it off afterwards, and a relink writes over the old program.
/// The first debug section starts inside the program's last page.
#[test]
fn a_debug_file_written_with_the_program_matches_one_split_off_later() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let input = t.object(
        "large.s",
        ".text\n.globl _start\n.type _start,@function\n_start: ret\n.data\n.fill 5000,1,3\n\
         .section .comment,\"MS\",@progbits,1\n.asciz \"one\"\n\
         .section .debug_first,\"\",@progbits\n.fill 41000003,1,93\n\
         .section .debug_last,\"\",@progbits\n.p2align 4\n.fill 30000001,1,41\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    for personality in ["ld.bfd", "ld.lld"] {
        let program = t.path(personality);
        let debug = t.path(&format!("{personality}.dbg"));
        let link = |workers: &str| {
            uncached(bald_bfd_executable())
                .args(["-flavor", personality, "--build-id=sha1", "--separate-debug-file"])
                .arg(format!("--threads={workers}"))
                .arg("-o")
                .arg(&program)
                .arg(&input)
                .checked_output();
            (std::fs::read(&program).unwrap(), std::fs::read(&debug).unwrap())
        };
        let split = link("1");
        assert!(split.1.len() > 71_000_000 && split.0.len() < 100_000);
        let relinked = link("8");
        assert!(split == relinked, "{personality}: over an old program");
        std::fs::remove_file(&program).unwrap();
        std::fs::remove_file(&debug).unwrap();
        assert!(split == link("8"), "{personality}: from nothing");
        let link = readelf_stdout(&["-p", ".gnu_debuglink"], &program);
        assert!(link.contains(&format!("{personality}.dbg")), "{link}");
    }
}

/// GNU ld's layout puts `.note.ABI-tag` after the code. The debug file kept it
/// at that offset, and with it a hole as large as the program.
#[test]
fn a_note_after_the_code_does_not_keep_the_programs_extent() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let input = t.object(
        "note.s",
        ".text\n.globl _start\n_start: ret\n.fill 4000000,1,0x90\n\
         .section .rodata,\"a\",@progbits\n.fill 4000000,1,7\n\
         .section .note.ABI-tag,\"a\",@note\n.p2align 2\n.long 4,16,1\n.asciz \"GNU\"\n.long 0,3,2,0\n\
         .section .debug_info,\"\",@progbits\n.fill 100,1,41\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let program = t.path("prog");
    uncached(bald_bfd_executable())
        .args(["-flavor", "ld.bfd", "--build-id=sha1", "--separate-debug-file", "-o"])
        .arg(&program)
        .arg(&input)
        .checked_output();
    let debug = t.path("prog.dbg");
    assert!(std::fs::metadata(&debug).unwrap().len() < 200_000);
    let notes = |file: &Path| {
        let text = readelf_stdout(&["-nW"], file);
        assert!(text.contains("ABI: 3.2.0") && text.contains("Build ID:"), "{text}");
        text.lines().filter(|line| line.contains("Build ID:")).map(str::to_owned).collect::<Vec<_>>()
    };
    assert_eq!(notes(&program), notes(&debug));
}

/// Options that rewrite the finished image must leave the program's segments
/// alone. They cut each one off at its last section, so an incremental
/// layout's reserved room became a read-only segment with a `.bss`, which
/// QEMU refuses to load; and RISC-V's attributes segment kept its old offset.
#[test]
fn rewriting_an_incremental_image_keeps_its_segments() {
    skip_unless!(available("llvm-mc"));
    for triple in ["x86_64-linux-gnu", "riscv64-linux-gnu"] {
        let t = TestDir::new();
        let source = t.write(
            "a.s",
            ".text\n.globl _start\n_start:\n.cfi_startproc\nnop\n.cfi_endproc\n\
             .section .rodata,\"a\",@progbits\n.long 1\n.data\n.quad _start\n.bss\n.zero 64\n\
             .section .debug_foo,\"\",@progbits\n.fill 4099,1,7\n",
        );
        let object = t.path("a.o");
        std::process::Command::new("llvm-mc")
            .args(["-filetype=obj", "-riscv-add-build-attributes", "-g", "-triple", triple])
            .args([&source, Path::new("-o"), &object])
            .checked_as("assemble the image");
        for personality in ["ld.bfd", "ld.lld"] {
            let segments = |options: &[&str]| {
                let program = t.path("prog");
                uncached(bald_bfd_executable())
                    .args(["-flavor", personality, "--incremental", "--eh-frame-hdr"])
                    .args(options)
                    .arg("-o")
                    .args([&program, &object])
                    .checked_output();
                let headers = readelf_stdout(&["-lW"], &program);
                let loads: Vec<_> =
                    headers.lines().filter(|line| line.starts_with("  LOAD ")).map(str::to_owned).collect();
                assert!(loads.len() > 1, "{headers}");
                // Only the attributes section moves, and its segment with it.
                let attributes = headers.lines().find(|line| line.trim_start().starts_with("RISCV_ATTRIBUT"));
                assert_eq!(attributes.is_some(), triple.starts_with("riscv"), "{headers}");
                if let Some(line) = attributes {
                    let fields: Vec<_> = line.split_whitespace().collect();
                    let number = |field: &str| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap();
                    let sections = readelf_stdout(&["-SW"], &program);
                    let section = sections.lines().find(|line| line.contains(" .riscv.attributes ")).unwrap();
                    let section: Vec<_> =
                        section.split(" .riscv.attributes ").nth(1).unwrap().split_whitespace().collect();
                    assert_eq!(
                        (number(fields[1]), number(fields[4])),
                        (number(section[2]), number(section[3])),
                        "{options:?}\n{headers}{sections}"
                    );
                }
                loads
            };
            let plain = segments(&[]);
            for options in [&["--separate-debug-file"][..], &["--gdb-index", "--debug-names"]] {
                assert_eq!(segments(options), plain, "{triple} {personality} {options:?}");
            }
        }
    }
}
