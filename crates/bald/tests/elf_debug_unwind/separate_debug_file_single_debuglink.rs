#![cfg(target_os = "linux")]
//! `--separate-debug-file` appends a `.gnu_debuglink` naming the new debug
//! file. An input's own `.gnu_debuglink` (from a `-r` link that also split
//! its debug info) stayed in front of it, so gdb loaded the stale file.
//! bfd's other debugging sections (`.line`, `.debug`) also stayed.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, uncached};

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
