#![cfg(target_os = "linux")]
//! GNU ld sets an --as-needed library aside when only weak references use
//! it, but a kept library's DT_NEEDED entry for it loads it again from the
//! file the command line named, before any search path. Loaded as a
//! dependency, it binds the weak references, with no DT_NEEDED of its own.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};
use std::process::Command;

#[test]
fn a_set_aside_as_needed_library_needed_by_a_kept_one_binds_weak_references() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    std::fs::create_dir(t.path("hidden")).unwrap();
    let shared = |t: &TestDir, name: &str, object: &std::path::Path, needed: &[&str]| {
        command_in(bald_bfd_executable(), t.dir.path())
            .args(["-flavor", "ld.bfd", "-shared", "-soname", name, "-o"])
            .arg(t.path(&format!("hidden/{name}")))
            .arg(object)
            .args(needed)
            .checked_output();
    };
    let one = t.obj("one.c", "int an1(void) { return 1; }\n", &["-fPIC"]);
    shared(&t, "liban1.so", &one, &[]);
    let two = t.obj("two.c", "int an1(void);\nint an2(void) { return an1(); }\n", &["-fPIC"]);
    shared(&t, "liban2.so", &two, &["hidden/liban1.so"]);
    // Exit with an2() plus an1() when the weak an1 is bound: 2, else 1.
    let main = t.object(
        "m.s",
        ".text\n.weak an1\n.globl _start\n_start:\n  call an2\n  mov %eax, %ebx\n  mov $an1, %ecx\n  \
         test %ecx, %ecx\n  jz 1f\n  call *%rcx\n  add %eax, %ebx\n1:\n  mov %ebx, %edi\n  mov $60, %eax\n  syscall\n",
    );
    let output = uncached_in(bald_bfd_executable(), t.dir.path())
        .args(["-flavor", "ld.bfd", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-o", "out"])
        .arg(&main)
        .args(["--as-needed", "hidden/liban2.so", "hidden/liban1.so"])
        .checked_output();
    assert!(output.status.success());
    let dynamic = Command::new("readelf").args(["-dW"]).arg(t.path("out")).checked_output();
    let dynamic = String::from_utf8_lossy(&dynamic.stdout);
    assert!(dynamic.contains("[liban2.so]") && !dynamic.contains("[liban1.so]"), "{dynamic}");
    let status = Command::new(t.path("out")).env("LD_LIBRARY_PATH", t.path("hidden")).status().unwrap();
    assert_eq!(status.code(), Some(2), "the weak an1 binds to the dependency's definition");
}

/// The same when the command line names a development symlink
/// (`liban1.so`) of a library whose soname is `liban1.so.1`: loaded again
/// for the kept library's `liban1.so.1`, it answers to that name. It still
/// binds the weak reference, and `--copy-dt-needed-entries` copies no
/// `liban1.so` entry, which runtime-only systems would not resolve.
#[test]
fn a_set_aside_library_named_by_its_dev_symlink_answers_to_its_soname() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    std::fs::create_dir(t.path("hidden")).unwrap();
    let shared = |t: &TestDir, file: &str, soname: &str, object: &std::path::Path, needed: &[&str]| {
        command_in(bald_bfd_executable(), t.dir.path())
            .args(["-flavor", "ld.bfd", "-shared", "-soname", soname, "-o"])
            .arg(t.path(&format!("hidden/{file}")))
            .arg(object)
            .args(needed)
            .checked_output();
    };
    let one = t.obj("one.c", "int an1(void) { return 1; }\n", &["-fPIC"]);
    shared(&t, "liban1.so.1", "liban1.so.1", &one, &[]);
    std::os::unix::fs::symlink("liban1.so.1", t.path("hidden/liban1.so")).unwrap();
    let two = t.obj("two.c", "int an1(void);\nint an2(void) { return an1(); }\n", &["-fPIC"]);
    shared(&t, "liban2.so", "liban2.so", &two, &["hidden/liban1.so"]);
    let main = t.object(
        "m.s",
        ".text\n.weak an1\n.globl _start\n_start:\n  call an2\n  mov %eax, %ebx\n  mov $an1, %ecx\n  \
         test %ecx, %ecx\n  jz 1f\n  call *%rcx\n  add %eax, %ebx\n1:\n  mov %ebx, %edi\n  mov $60, %eax\n  syscall\n",
    );
    for (output, copy) in [("plain", &[][..]), ("copied", &["--copy-dt-needed-entries"])] {
        uncached_in(bald_bfd_executable(), t.dir.path())
            .args(["-flavor", "ld.bfd", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-o", output])
            .arg(&main)
            .args(copy)
            .args(["hidden/liban2.so", "--as-needed", "hidden/liban1.so"])
            .checked_output();
        let dynamic = Command::new("readelf").args(["-dW"]).arg(t.path(output)).checked_output();
        let dynamic = String::from_utf8_lossy(&dynamic.stdout);
        assert!(dynamic.contains("[liban2.so]") && !dynamic.contains("[liban1.so"), "{output}:\n{dynamic}");
        let status = Command::new(t.path(output)).env("LD_LIBRARY_PATH", t.path("hidden")).status().unwrap();
        assert_eq!(status.code(), Some(2), "{output}: the weak an1 binds to the dependency's definition");
    }
}
