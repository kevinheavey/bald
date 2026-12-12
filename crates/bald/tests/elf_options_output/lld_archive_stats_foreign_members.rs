#![cfg(target_os = "linux")]
//! lld's `--print-archive-stats` counts only the members it can load
//! (relocatable ELF and bitcode), and its warning about any other member
//! names the archive and the member separately.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::command_in;
use std::process::Command;

#[test]
fn stats_skip_foreign_members() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let main = t.object("m.s", ".globl _start\n_start: call f\nret\n.section .note.GNU-stack,\"\",@progbits\n");
    let lib = t.object("l.s", ".globl f\nf: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let other = t.object("u.s", ".globl g\ng: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let note = t.write("note.txt", "hello\n");
    let archive = t.path("libmix.a");
    let status = Command::new("ar").arg("rc").arg(&archive).arg(&lib).arg(&note).arg(&other).status().unwrap();
    assert!(status.success());
    let output = command_in(bald_test_support_base::bald_bfd_executable(), t.path("x").parent().unwrap())
        .args(["-flavor", "ld.lld", "-o", "out", main.to_str().unwrap(), "libmix.a", "--print-archive-stats=-"])
        .output()
        .unwrap();
    let (stdout, stderr) = (String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    assert!(output.status.success(), "{stderr}");
    assert_eq!(stdout, "members\textracted\tarchive\n2\t1\tlibmix.a\n");
    assert!(stderr.contains("libmix.a: archive member 'note.txt' is neither ET_REL nor LLVM bitcode"), "{stderr}");
}
