//! Thread-local data and lists of constructors are one range each, also if
//! their parts have different attributes. LLD puts a read-only part into a
//! second section, where no thread and no startup code finds it.

use bald_test_support_pe::pe::{P, pe_section_bytes, run};
use std::process::Command;

fn link(t: &P, flavor: &str, args: &[&str]) {
    let bald = bald_test_support_base::bald_executable();
    run(Command::new(bald).env("BALD_CACHE", "0").current_dir(t.dir.path()).args(["-flavor", flavor]).args(args));
}

#[test]
fn thread_local_data_of_any_attributes_are_in_one_template() {
    let Some(t) = P::with_extra_tools(&[]) else { return };
    t.assemble(
        "a",
        "x86_64-pc-windows-msvc",
        ".globl main\nmain: ret\n.section .tls,\"dw\"\n.long 1\n.section .tls$a,\"dr\"\n.long 2\n\
         .section .tls$b,\"bw\"\n.zero 4\n.section .tls$c,\"dw\"\n.long 4\n",
    );
    link(&t, "link", &["/entry:main", "/subsystem:console", "/opt:noref", "/out:a.exe", "a.obj"]);
    let bytes: Vec<u8> = [1u32, 2, 0, 4].iter().flat_map(|value| value.to_le_bytes()).collect();
    assert_eq!(pe_section_bytes(&t.path("a.exe"), b".tls")[..16], bytes);
}

#[test]
fn constructors_of_any_attributes_run_by_priority() {
    let Some(t) = P::with_extra_tools(&[]) else { return };
    t.assemble(
        "a",
        "x86_64-w64-mingw32",
        ".globl main\nmain: leaq __CTOR_LIST__(%rip), %rax\nret\n.section .ctors.3,\"dw\"\n.quad 0x1234567803\n\
         .section .ctors.5,\"dr\"\n.quad 0x1234567805\n.section .ctors.7,\"dw\"\n.quad 0x1234567807\n",
    );
    link(&t, "ld.lld", &["-m", "i386pep", "-e", "main", "-o", "a.exe", "a.obj"]);
    let image = std::fs::read(t.path("a.exe")).unwrap();
    let list: Vec<u8> =
        [u64::MAX, 0x1234567803, 0x1234567805, 0x1234567807, 0].iter().flat_map(|value| value.to_le_bytes()).collect();
    assert!(bald_test_support_pe::pe::contains_bytes(&image, &list));
}
