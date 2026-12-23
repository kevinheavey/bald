//! What the errors of a failed PE link name: every symbol, demangled, the
//! source lines, functions and objects that use or define it, and the input
//! or option at fault.

use crate::support::{assemble, bald_command, cc_for, clang_tools};
use bald_test_support_pe::pe::P;
use std::process::Command;

const X64: &str = "x86_64-pc-windows-msvc";

/// lld-link in the directory of `t`, so that messages name inputs as given.
fn lld_link(t: &P, args: &[&str]) -> Command {
    let mut command = bald_command(t, "lld-link");
    command.current_dir(t.path("")).args(["/subsystem:console", "/entry:start", "/nodefaultlib", "/out:o.exe"]);
    command.args(args);
    command
}

/// A failed link's standard error.
#[track_caller]
fn fails(mut command: Command) -> String {
    let output = command.output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(!output.status.success(), "{stderr}");
    stderr
}

#[track_caller]
fn has(text: &str, parts: &[&str]) {
    for part in parts {
        assert!(text.contains(part), "missing {part:?} in:\n{text}");
    }
}

/// A bad machine, directive or debug section names its object.
#[test]
fn errors_in_an_object_name_the_object() {
    if !clang_tools(&["llvm-mc"]) {
        return;
    }
    let t = P::new();
    let start = ".globl start\nstart:\n ret\n";
    assemble(&t, "reloc", ".globl start\nstart:\n movl $x, %eax\n ret\n.data\nx: .long 1\n");
    has(&fails(lld_link(&t, &["reloc.obj", "/machine:x86"])), &["reloc.obj: input machine 0x8664"]);
    assemble(&t, "merge", &format!("{start}.section .drectve,\"yn\"\n.ascii \"/merge:zz\"\n"));
    has(&fails(lld_link(&t, &["merge.obj"])), &["merge.obj: /MERGE requires source=destination"]);
    assemble(&t, "symbols", &format!("{start}.section .debug$S,\"dr\"\n.long 4, 0xf1, 0x100\n"));
    has(&fails(lld_link(&t, &["symbols.obj", "/debug"])), &["symbols.obj: ", "truncated CodeView debug subsection"]);
    assemble(&t, "types", &format!("{start}.section .debug$T,\"dr\"\n.long 4\n.short 0x50, 0x1515\n"));
    has(&fails(lld_link(&t, &["types.obj", "/debug"])), &["types.obj: ", "truncated CodeView record"]);
}

/// An ELF library member is called that, not COFF for an unknown machine.
#[test]
fn an_elf_library_member_is_not_taken_for_an_unknown_machine() {
    if !clang_tools(&["llvm-ar"]) {
        return;
    }
    let t = P::new();
    cc_for(&t, X64, "use.c", "void f(void); void start(void) { f(); }\n", &[]);
    cc_for(&t, "x86_64-linux-gnu", "elf.c", "void f(void) {}\n", &[]);
    let archived = Command::new("llvm-ar").current_dir(t.path("")).args(["rc", "elf.lib", "elf.obj"]).status();
    assert!(archived.unwrap().success());
    has(&fails(lld_link(&t, &["use.obj", "elf.lib"])), &["elf.lib(elf.obj): not a COFF object, but ELF\n"]);
}

/// A statement after `LIBRARY name` is not one of its attributes.
#[test]
fn an_unknown_definition_statement_is_reported_on_its_own_line() {
    if !clang_tools(&[]) {
        return;
    }
    let t = P::new();
    cc_for(&t, X64, "ok.c", "int start(void) { return 0; }\n", &[]);
    std::fs::write(t.path("bad.def"), "LIBRARY foo\nBOGUS x\n").unwrap();
    has(&fails(lld_link(&t, &["ok.obj", "/dll", "/def:bad.def"])), &["bad.def:2: unknown directive: BOGUS"]);
}

/// Every duplicate resource is reported, and one with the manifest the
/// linker makes does not name a temporary file.
#[test]
fn duplicate_resources_are_all_reported_by_stable_names() {
    if !clang_tools(&["llvm-rc"]) {
        return;
    }
    let t = P::new();
    cc_for(&t, X64, "ok.c", "int start(void) { return 0; }\n", &[]);
    for name in ["r1", "r2"] {
        let script = "1 RCDATA { \"a\" }\n2 RCDATA { \"b\" }\n1 24 { \"<assembly/>\" }\n";
        std::fs::write(t.path(&format!("{name}.rc")), script).unwrap();
        let status = Command::new("llvm-rc")
            .current_dir(t.path(""))
            .args(["/fo", &format!("{name}.res"), &format!("{name}.rc")])
            .status();
        assert!(status.unwrap().success());
    }
    let error = fails(lld_link(&t, &["ok.obj", "r1.res", "r2.res", "/manifest:no"]));
    has(&error, &["name ID 1/", "name ID 2/", "r1.res", "r2.res"]);
    let error = fails(lld_link(&t, &["ok.obj", "r1.res", "/manifest:embed"]));
    has(&error, &["type MANIFEST", "in r1.res and in <embedded manifest>"]);
}
