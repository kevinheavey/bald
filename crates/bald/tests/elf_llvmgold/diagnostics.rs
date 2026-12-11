use super::support::{Case, combined_output};
use std::fs;

#[test]
fn bad_alias() {
    let Some(t) = Case::new("X86/bad-alias.ll", &["FileCheck", "llvm-as"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.check(
        &combined_output(t.link_error(&["--plugin-opt=emit-llvm", "-shared", "tmp.o", "-o", "tmp2.o"])),
        &[t.source()],
    );
}

#[test]
fn error_unopenable() {
    let Some(t) = Case::new("X86/error-unopenable.ll", &["FileCheck", "llvm-as"]) else { return };
    t.tool("llvm-as", &["-o", "tmp", t.source()]);
    t.check(
        &combined_output(t.link_error(&["--plugin-opt=obj-path=tmp/nonexistent-dir/foo.o", "tmp", "-o", "tmp2"])),
        &[t.source()],
    );
}

#[test]
fn invalid() {
    let Some(t) = Case::new("X86/invalid.ll", &["FileCheck"]) else { return };
    t.check(&combined_output(t.link_error(&[&t.fixture("Inputs/invalid.bc"), "-o", "tmp2"])), &[t.source()]);
}

#[test]
fn irmover_error() {
    let Some(t) = Case::new("X86/irmover-error.ll", &["FileCheck", "llvm-as"]) else { return };
    t.tool("llvm-as", &["-o", "tmp1.bc", t.source()]);
    t.tool("llvm-as", &["-o", "tmp2.bc", &t.fixture("Inputs/irmover-error.ll")]);
    t.check(&combined_output(t.link_error(&["-o", "tmp", "tmp1.bc", "tmp2.bc"])), &[t.source()]);
}

#[test]
fn invalid_dir() {
    let Some(t) = Case::new("invalid-dir.ll", &["llvm-as"]) else { return };
    fs::create_dir(t.path("tmp.output")).unwrap();
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    let error = t.link_error(&["-shared", "tmp.o", "-o", "tmp.output"]);
    let message = String::from_utf8_lossy(&error.stderr);
    assert!(message.contains("tmp.output") && message.to_ascii_lowercase().contains("is a directory"), "{message}");
    assert!(t.path("tmp.output").is_dir());
}
