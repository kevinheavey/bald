#![cfg(target_os = "linux")]
//! In `--as-needed --start-group liba.so libb.so --end-group`, GNU ld can
//! load `libb.so` first and `liba.so` on the next pass, once `libb.so` needs
//! it. The library that loaded first then supplies a name that both have.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::bald_ld;
use std::path::PathBuf;
use std::process::Command;

const STACK: &str = ".section .note.GNU-stack,\"\",@progbits\n";

/// A library whose `x` returns `number`, and whose `d` holds it in `size`
/// bytes, both with its own version.
fn library(t: &mut TestDir, name: &str, version: &str, (number, size): (u32, u32), more: &str) -> PathBuf {
    let object = t.object(
        &format!("{name}.s"),
        &format!(
            ".text\n.globl x\n.type x,@function\nx: mov ${number}, %eax\n ret\n{more}.data\n.globl d\n.type d,@object\n\
             .size d,{size}\nd: .long {number}\n.zero {}\n{STACK}",
            size - 4
        ),
    );
    let (script, output) = (t.path(&format!("{name}.map")), t.path(&format!("{name}.so")));
    std::fs::write(&script, format!("{version} {{ global: *; }};\n")).unwrap();
    bald_ld()
        .args(["-flavor", "ld.bfd", "-shared", "-soname", &format!("{name}.so"), "-o"])
        .arg(&output)
        .arg(format!("--version-script={}", script.display()))
        .arg(&object)
        .checked_output();
    output
}

#[test]
fn the_library_that_loads_first_supplies_a_name() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let first = library(&mut t, "liba", "VA", (1, 4), ".globl y\n.type y,@function\ny: mov $1, %eax\n ret\n");
    let second = library(&mut t, "libb", "VB", (2, 32), ".globl b\n.type b,@function\nb: jmp y@PLT\n");
    // Weak references load no library.
    let main = t.object(
        "main.s",
        &format!(
            ".text\n.weak x,d\n.globl _start\n_start:\n call b@PLT\n mov %eax, %ebx\n call x@PLT\n lea (%rbx,%rax,8), %ebx\n\
             mov d(%rip), %eax\n shl $6, %eax\n lea (%rbx,%rax), %edi\n mov $60, %eax\n syscall\n{STACK}"
        ),
    );
    let bald = |args: &[&str]| {
        let mut command = bald_ld();
        command.args(["-flavor", "ld.bfd"]).args(args);
        command
    };
    let check = |label: &str, mut linker: Command, group: bool, version: &str, code: i32| {
        let output = t.path(&format!("{label}-{group}"));
        linker.args(["-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-o"]).arg(&output).arg(&main);
        if group {
            linker.args(["--as-needed", "--start-group"]).args([&first, &second]).arg("--end-group");
        } else {
            linker.args([&first, &second]);
        }
        linker.checked_as(label);
        let symbols = Command::new("readelf").args(["-W", "--dyn-syms"]).arg(&output).checked_output();
        let symbols = String::from_utf8(symbols.stdout).unwrap();
        for name in ["x", "d"] {
            assert!(symbols.contains(&format!(" {name}@{version}")), "{label} group={group}\n{symbols}");
        }
        let status = Command::new(&output).env("LD_LIBRARY_PATH", t.dir.path()).status().unwrap();
        assert_eq!(status.code(), Some(code), "{label} group={group}");
    };
    // `x` is 1 or 2 eights and `d` 1 or 2 times 64. `b` adds 1.
    for (group, version, code) in [(true, "VB", 145), (false, "VA", 73)] {
        check("one", bald(&["--threads=1"]), group, version, code);
        check("four", bald(&["--threads=4"]), group, version, code);
        if let Some(ld) = bald_test_support_elf::elf_script::system_ld() {
            check("gnu", Command::new(ld), group, version, code);
        }
    }
}
