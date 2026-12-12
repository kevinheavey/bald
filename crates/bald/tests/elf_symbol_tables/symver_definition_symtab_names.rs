#![cfg(target_os = "linux")]
//! `.symtab` names of `.symver` definitions, cold and retained: GNU ld 2.44
//! and bald keep `foo@V1` and `foo@@V2`, while LLD writes two plain `foo`
//! entries; bald's ld.lld writes `foo` for the default version but keeps
//! `foo@V1`, so no two globals share a name (LLD #120192); `.dynsym` exports
//! `foo` from a shared object.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::{gnu_ld, have};
use bald_test_support_lld::{Flavor, reference_lld_path};

#[test]
fn symver_definitions_keep_versioned_symtab_names_only_under_gnu() {
    bald_test_support_host_tools::skip_unless!(
        elf_x86_64_host() && have(&["clang", "readelf"]) && gnu_ld().is_file(),
        "skipping: needs clang, readelf and GNU ld 2.44 on an x86-64 Linux ELF host"
    );
    let t = AsmLinks::new();
    let obj = t.obj(
        "versions",
        ".text\n.globl _start,f1,f2\n_start: ret\nf1: ret\nf2: ret\n.symver f1,foo@V1\n.symver f2,foo@@V2\n",
    );
    t.write("versions.map", "V1 {}; V2 {} V1;");
    let pairs = [(false, gnu_ld(), t.bald("ld.bfd")), (true, reference_lld_path(Flavor::LdLld), t.bald("ld.lld"))];
    for (lld, reference, bald) in &pairs {
        for flags in [&[][..], &["-shared", "--version-script", "versions.map"]] {
            for (linker, warm) in [(reference, false), (bald, false), (bald, true), (bald, true)] {
                let what = format!("{} {flags:?} warm={warm}", linker.display());
                let warm_flags: &[&str] = if warm { &["--stats", "--incremental"] } else { &[] };
                t.link_to_ok(linker, "out", &[flags, warm_flags, &[&obj]].concat(), warm);
                let image = Image::read(&t.path("out"));
                let symbols = image.symbol_records(false);
                if *lld {
                    let lld_itself = linker == reference;
                    assert!(symbols.contains_key("foo"), "{what}");
                    assert!(!symbols.contains_key("foo@@V2"), "{what}: {symbols:?}");
                    assert_eq!(symbols.contains_key("foo@V1"), !lld_itself, "{what}: {symbols:?}");
                    let readelf = t.readelf("-sW");
                    let symtab = readelf.split("Symbol table '.symtab'").nth(1).unwrap();
                    let rows = symtab.lines().filter(|row| row.split_whitespace().last() == Some("foo")).count();
                    assert_eq!(rows, if lld_itself { 2 } else { 1 }, "{what}: {symtab}");
                } else {
                    assert!(symbols.contains_key("foo@V1") && symbols.contains_key("foo@@V2"), "{what}: {symbols:?}");
                }
                if !flags.is_empty() {
                    assert!(image.symbol_records(true).contains_key("foo"), "{what}");
                }
            }
        }
    }
}
