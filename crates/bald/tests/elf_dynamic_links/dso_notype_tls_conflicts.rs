#![cfg(target_os = "linux")]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_elf::elf_harness::bald_ld;
use std::fmt::Write as _;
use std::process::Command;

fn definitions(extra: usize) -> String {
    let mut source = String::from(".data\n");
    for i in 0..extra {
        writeln!(source, ".globl extra{i}\nextra{i}: .byte 1").unwrap();
    }
    source
}

#[test]
fn large_library_checks_tls_against_another_library_without_a_native_reference() {
    // One TLS definition in addition to the padding. Exercise both sides
    // of the 4,096-key parallel threshold.
    for extra in [0, 4094, 4095, 4096] {
        check_library_collision(extra);
    }
}

fn check_library_collision(extra: usize) {
    let Some(mut t) = TestDir::x86_64() else { return };
    let entry = t.object("entry.s", ".text\n.globl _start\n_start: ret\n");
    let mut source = definitions(extra);
    source.push_str(".section .tdata,\"awT\",@progbits\n.globl value\n.type value,@tls_object\nvalue: .long 5\n");
    let tls = t.object("tls.s", &source);
    let plain = t.object("plain.s", ".data\n.globl value\n.type value,@object\nvalue: .long 9\n");
    let (a, b) = (t.path("tls.so"), t.path("plain.so"));
    for (object, library) in [(&tls, &a), (&plain, &b)] {
        output_ok(Command::new("ld").args(["-shared", "--hash-style=gnu"]).arg(object).arg("-o").arg(library), "DSO");
    }
    for inputs in [[&a, &b], [&b, &a]] {
        let result = bald_ld().args(["--no-fork", "-o"]).arg(t.path("out")).arg(&entry).args(inputs).output().unwrap();
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && error.contains("TLS definition") && error.contains("mismatches non-TLS"),
            "{error}"
        );
    }
}

#[test]
fn gnu_notype_dso_conflicts_with_native_tls_in_both_orders() {
    // This library has no TLS. The cache hit for the native definition
    // still requires its record, even when the other names are all misses.
    for extra in [0, 4094, 4095, 4096] {
        check_native_collision(extra);
    }
}

fn check_native_collision(extra: usize) {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source = definitions(extra);
    source.push_str(".globl value\nvalue: .long 9\n");
    let plain = t.object("plain.s", &source);
    let dso = t.path("plain.so");
    output_ok(Command::new("ld").args(["-shared", "--hash-style=gnu"]).arg(&plain).arg("-o").arg(&dso), "DSO");
    for binding in ["globl", "weak"] {
        let tls = t.object("tls.s", &format!(".text\n.globl _start\n_start: ret\n.section .tdata,\"awT\",@progbits\n.{binding} value\n.type value,@tls_object\nvalue: .long 5\n"));
        for first in [false, true] {
            let inputs = if first { [&tls, &dso] } else { [&dso, &tls] };
            let result = bald_ld().args(["--no-fork", "-o"]).arg(t.path("out")).args(inputs).output().unwrap();
            let error = String::from_utf8_lossy(&result.stderr);
            assert!(!result.status.success(), "{binding}, first={first}: {error}");
            assert!(error.contains("TLS definition") && error.contains("mismatches non-TLS"), "{error}");
        }
    }
}

#[test]
fn lld_whole_archive_refuses_dynamic_members_but_lazy_search_warns() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("lib.s", ".text\n.globl fun\nfun: ret\n");
    let dso = t.path("lib.so");
    output_ok(Command::new("ld").arg("-shared").arg(&object).arg("-o").arg(&dso), "DSO");
    let archive = t.path("lib.a");
    output_ok(Command::new("ar").arg("rcs").arg(&archive).arg(&dso), "archive");
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    for whole in [false, true] {
        let mut command = Command::new(&lld);
        command.args(["--no-fork", "-m", "elf_x86_64", "-shared", "-o"]).arg(t.path("out"));
        if whole {
            command.arg("--whole-archive");
        }
        let result = command.arg(&archive).output().unwrap();
        let error = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.success(), !whole, "{error}");
        assert!(error.contains(if whole { "not a relocatable" } else { "neither ET_REL" }), "{error}");
    }
    let untyped =
        Command::new(&lld).args(["--no-fork", "-shared", "-o"]).arg(t.path("untyped")).arg(&archive).output().unwrap();
    let error = String::from_utf8_lossy(&untyped.stderr);
    assert!(!untyped.status.success(), "{error}");
    assert!(error.contains("neither ET_REL") && error.contains("target emulation unknown"), "{error}");
    let typed = Command::new(&lld)
        .args(["--no-fork", "-shared", "-o"])
        .arg(t.path("typed"))
        .arg(&object)
        .arg(&archive)
        .output()
        .unwrap();
    let warning = String::from_utf8_lossy(&typed.stderr);
    assert!(typed.status.success() && warning.contains("neither ET_REL"), "{warning}");
    let image = std::fs::read(t.path("typed")).unwrap();
    assert_eq!(&image[..4], b"\x7fELF");
    assert_eq!(image[4], 2);
    assert_eq!(u16::from_le_bytes(image[16..18].try_into().unwrap()), 3);
    assert_eq!(u16::from_le_bytes(image[18..20].try_into().unwrap()), 62);
}
