#![cfg(target_os = "linux")]
//! LLD reads each `--symbol-ordering-file` name once, warns about a repeat
//! only under `--warn-symbol-ordering` (the default), and calls a local in
//! a discarded section discarded.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, uncached};

#[test]
fn symbol_ordering_names_are_read_once_and_classified() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object(
        "a.s",
        ".globl _start, f1, f2\n.text\n_start: ret\n.section .text.f1,\"ax\"\nf1: ret\n\
         .section .text.f2,\"ax\"\nf2: ret\n.section .text.local,\"ax\"\nlocfn: ret\n",
    );
    let order = t.write("ord", "f2\nf1\nf2\nlocfn\n");
    let link = |extra: &[&str]| {
        let output = uncached(bald_bfd_executable())
            .args(["-flavor", "ld.lld"])
            .arg(&object)
            .arg(format!("--symbol-ordering-file={}", order.display()))
            .args(extra)
            .output_file(t.path("out"))
            .output()
            .unwrap();
        (output.status.success(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let (ok, stderr) = link(&["--no-warn-symbol-ordering", "--fatal-warnings"]);
    assert!(ok && stderr.is_empty(), "{stderr}");
    let (ok, stderr) = link(&["--gc-sections"]);
    assert!(ok, "{stderr}");
    let duplicate = format!("{}: duplicate ordered symbol: f2", order.display());
    assert_eq!(stderr.matches(&duplicate).count(), 1, "{stderr}");
    assert_eq!(stderr.matches("unable to order discarded symbol: f2").count(), 1, "{stderr}");
    assert!(stderr.contains("a.o: unable to order discarded symbol: locfn"), "{stderr}");
    assert!(!stderr.contains("no such symbol"), "{stderr}");
}
