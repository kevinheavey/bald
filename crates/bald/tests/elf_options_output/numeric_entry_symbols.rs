#![cfg(target_os = "linux")]
//! A numeric `-e` is an address, not a symbol name.

use bald_test_support_base::bald_as;
use std::process::Command;

/// GNU ld 2.44 (and lld) take `-e 0x401002` as the entry address and add
/// no symbol for it; Bald set the right entry but also wrote an undefined
/// symbol named `0x401002` to `.symtab`.
#[test]
fn numeric_entry_adds_no_undefined_symbol() {
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    let source = dir.join("s.s");
    std::fs::write(&source, ".globl _start\n_start: nop\nnop\nret\n.section .note.GNU-stack,\"\",@progbits\n").unwrap();
    let object = dir.join("s.o");
    let out = Command::new("llvm-mc")
        .args(["-filetype=obj", "-triple", "x86_64-linux-gnu"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output()
        .unwrap();
    assert!(out.status.success(), "llvm-mc: {}", String::from_utf8_lossy(&out.stderr));
    for (flavor, extra) in [("ld.bfd", &[][..]), ("ld.bfd", &["-shared"]), ("ld.lld", &[])] {
        let entry = if extra.is_empty() { "0x401002" } else { "0x1000" };
        let out = Command::new(bald_as(dir, flavor))
            .current_dir(dir)
            .env("BALD_CACHE", "0")
            .args(["s.o", "-o", "out", "-e", entry])
            .args(extra)
            .output()
            .unwrap();
        assert!(out.status.success(), "{flavor} {extra:?}: {}", String::from_utf8_lossy(&out.stderr));
        let nm = Command::new("llvm-nm").arg(dir.join("out")).output().unwrap();
        let symbols = String::from_utf8_lossy(&nm.stdout);
        assert!(!symbols.contains(entry), "{flavor} {extra:?}: {symbols}");
    }
}
