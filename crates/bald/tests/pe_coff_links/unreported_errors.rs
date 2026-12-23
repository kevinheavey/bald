//! Links that lld-link, `ld.lld -m i386pep` or GNU ld refuse or warn about,
//! and that once succeeded here without a word.

use crate::support::GNU_LD;
use bald_test_support_lld::{Flavor, reference_lld};
use bald_test_support_pe::pe::{P, assembler, run};
use std::path::Path;
use std::process::{Command, Output};

const MAIN: &str = ".text\n.globl mainCRTStartup\nmainCRTStartup: ret\n";
const MSVC: [&str; 4] = ["/nodefaultlib", "/subsystem:console", "/entry:mainCRTStartup", "/out:out.exe"];
const MINGW: [&str; 6] = ["-m", "i386pep", "-e", "mainCRTStartup", "-o", "out.exe"];

fn assemble(t: &P, name: &str, triple: &str, source: &str) {
    std::fs::write(t.path(&format!("{name}.s")), source).unwrap();
    run(assembler(triple).arg("-o").arg(t.path(name)).arg(t.path(&format!("{name}.s"))));
}

fn msvc(t: &P, name: &str, source: &str) {
    assemble(t, name, "x86_64-pc-windows-msvc", source);
}

fn mingw(t: &P, name: &str, source: &str) {
    assemble(t, name, "x86_64-w64-windows-gnu", source);
}

fn directives(text: &str) -> String {
    format!("{MAIN}.section .drectve,\"yn\"\n.ascii \"{}\"\n", text.replace('"', "\\\""))
}

fn output(t: &P, mut command: Command, args: &[&str]) -> (Output, String) {
    let output = command.current_dir(t.dir.path()).args(args).output().unwrap();
    let text = String::from_utf8_lossy(&output.stderr).into_owned();
    (output, text)
}

/// Bald and the reference LLD of the same name.
fn both(t: &P, flavor: Flavor) -> [Command; 2] {
    [bald(t, if flavor == Flavor::LldLink { "lld-link" } else { "ld.lld" }), reference_lld(flavor)]
}

fn bald(t: &P, name: &str) -> Command {
    let mut command = Command::new(bald_test_support_base::bald_as(t.dir.path(), name));
    command.arg("--no-fork");
    command
}

/// Bald's GNU ld, and GNU ld itself where it is installed.
fn both_gnu(t: &P) -> Vec<Command> {
    let reference = Path::new(GNU_LD).is_file().then(|| Command::new(GNU_LD));
    std::iter::once(bald(t, "ld.bfd")).chain(reference).collect()
}

/// Only a local symbol of a section the link leaves out may be referred to:
/// a global one is undefined, unless another object defines it.
#[test]
fn mingw_references_to_globals_of_removed_sections_are_undefined() {
    let Some(t) = P::with_tools() else { return };
    let source = |global: &str| {
        format!(
            ".text\n.globl mainCRTStartup\nmainCRTStartup:\nleaq gone(%rip), %rax\nret\n\
             .section .gone,\"n\"\n{global}\ngone: .quad 1\n"
        )
    };
    mingw(&t, "global.o", &source(".globl gone"));
    mingw(&t, "local.o", &source(""));
    mingw(&t, "other.o", ".text\nnop\n.globl gone\ngone: ret\n");
    let commands = || both(&t, Flavor::LdLld).into_iter().chain(both_gnu(&t));
    for command in commands() {
        let (result, text) = output(&t, command, &[&MINGW[..], &["global.o"]].concat());
        assert!(!result.status.success());
        assert!(text.contains("undefined") && text.contains("gone"), "{text}");
    }
    for inputs in [&["local.o"][..], &["global.o", "other.o"]] {
        for command in commands() {
            let (result, text) = output(&t, command, &[&MINGW[..], inputs].concat());
            assert!(result.status.success(), "{inputs:?}: {text}");
        }
    }
    // `leaq` reaches the other object's definition.
    output(&t, bald(&t, "ld.bfd"), &[&MINGW[..], &["global.o", "other.o"]].concat());
    let (address, text) = bald_test_support_pe::pe::pe_section(&t.path("out.exe"), b".text");
    let displacement = i32::from_le_bytes(text[3..7].try_into().unwrap());
    let target = usize::try_from(7 + displacement).unwrap();
    assert_eq!(text[target - 1..=target], [0x90, 0xc3], "{address:#x}: {text:02x?}");
}
