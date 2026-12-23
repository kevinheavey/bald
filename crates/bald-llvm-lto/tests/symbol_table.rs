//! LLVM reads the symbol table its own producer wrote without checking it.
use bald_llvm_irsymtab::{bitstream, word};
use bald_llvm_lto::Session;
use bald_llvm_lto_bridge::Compiler;
use bald_test_support_lto::audit::Toolchain;
use std::process::Command;

const CHILD: &str = "BALD_TEST_SYMBOL_TABLE_CHILD";

#[test]
fn a_corrupt_symbol_table_is_an_error() {
    let Some(toolchain) = Toolchain::discover() else {
        return;
    };
    let temp = tempfile::tempdir().unwrap();
    let source = temp.path().join("input.c");
    let object = temp.path().join("input.bc");
    std::fs::write(&source, "int common; int answer(void) { return common; }").unwrap();
    for target in ["x86_64-apple-macosx13.0.0", "x86_64-pc-windows-msvc"] {
        let clang = Command::new(&toolchain.clang)
            .args(["-target", target, "-flto", "-fcommon", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .status();
        assert!(clang.unwrap().success());
        let good = std::fs::read(&object).unwrap();
        if let Ok(case) = std::env::var(CHILD) {
            let session = Session::open(&toolchain.library).unwrap();
            let compiler = Compiler::open(&toolchain.helper, session.runtime()).unwrap();
            compiler.comdats(&[("input.bc", &good)]).unwrap();
            let bad = corrupt(good, &case);
            let error = compiler.comdats(&[("input.bc", &bad)]).unwrap_err();
            assert!(format!("{error:#}").contains("malformed LLVM symbol table"), "{error:#}");
            continue;
        }
        // Each in its own process: reading a bad table can end it.
        for case in ["name", "uncommons", "symbols", "module", "triple"] {
            let output = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "a_corrupt_symbol_table_is_an_error"])
                .env(CHILD, case)
                .output()
                .unwrap();
            assert!(output.status.success(), "{case}: {}\n{}", output.status, String::from_utf8_lossy(&output.stdout));
        }
    }
}

/// `bytes` with one field of its symbol table out of bounds.
fn corrupt(mut bytes: Vec<u8>, case: &str) -> Vec<u8> {
    let table = bitstream::extract(&bytes).unwrap().symbols;
    let start = table.as_ptr() as usize - bytes.as_ptr() as usize;
    let (offset, value) = match case {
        // The first symbol's name.
        "name" => (word(table, 28).unwrap(), 0x7fff_0000u32),
        // No record is left for the symbol that says it has one.
        "uncommons" => (40, 0),
        "symbols" => (28, 0x7fff_0000),
        // The first module's last symbol.
        "module" => (word(table, 12).unwrap() + 4, 0x00ff_ffff),
        "triple" => (44, 0x7fff_0000),
        _ => unreachable!("{case}"),
    };
    bytes[start + offset..][..4].copy_from_slice(&value.to_le_bytes());
    bytes
}
