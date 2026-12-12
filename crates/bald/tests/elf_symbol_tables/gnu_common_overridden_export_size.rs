#![cfg(target_os = "linux")]
//! GNU ld keeps a COMMON's size and object type when a definition that
//! has neither (`a: .long 42`, no `.type`/`.size`) replaces it.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, uncached};

#[test]
fn an_overridden_common_keeps_its_size_and_type_in_dynsym() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let common = t.object("c.s", ".comm a,4,4\n");
    let definition = t.object("d.s", ".globl a\n.data\n.p2align 3\na: .long 42\n");
    for (name, inputs) in [("one", [&common, &definition]), ("two", [&definition, &common])] {
        let library = t.path(&format!("lib{name}.so"));
        uncached(bald_bfd_executable())
            .args(["-flavor", "ld.bfd", "-shared", "-o"])
            .arg(&library)
            .args(inputs)
            .checked_output();
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &library);
        let line = symbols.lines().find(|line| line.ends_with(" a")).unwrap_or_else(|| panic!("{symbols}"));
        let fields: Vec<&str> = line.split_whitespace().collect();
        assert_eq!((fields[2], fields[3]), ("4", "OBJECT"), "{name}: {line}");
    }
}
