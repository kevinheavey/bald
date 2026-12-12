use crate::support::{link_both, linked_images};
use bald_test_support_pe::pe::{P, run};
use std::process::Command;

/// The names of the PDB's `S_PUB32` records.
fn pdb_publics(pdb: &std::path::Path) -> Vec<String> {
    let dump = run(Command::new("llvm-pdbutil").args(["dump", "--publics"]).arg(pdb));
    let mut names: Vec<String> = dump
        .lines()
        .filter(|line| line.contains("S_PUB32"))
        .filter_map(|line| line.split('`').nth(1).map(str::to_owned))
        .collect();
    names.sort();
    names
}

/// lld-link resolves an undefined symbol through its `/ALTERNATENAME` by
/// turning it into a defined symbol of its own name at the target's address
/// (`Undefined::resolveWeakAlias` copies the `Defined`), so the alias name is a
/// public of the PDB (and an entry of `/DEBUG:SYMTAB`'s symbol table) next to
/// the target's.
#[test]
fn alternatename_alias_is_a_pdb_public() {
    let Some(t) = P::requiring(&["llvm-pdbutil"], "clang, llvm-readobj or llvm-pdbutil missing") else {
        return;
    };
    let object = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "weak.c",
        r#"
int hook_default(void) { return 5; }
#pragma comment(linker, "/alternatename:hook=hook_default")
int hook(void);
__declspec(dllexport) int call_hook(void) { return hook() + 1; }
"#,
        &["-O1"],
    );
    let object = object.to_str().unwrap().to_owned();
    let images = linked_images(link_both(&t, "weak", "dll", &["/dll", "/noentry", "/debug", &object]));
    let [reference, bald] = images.map(|image| pdb_publics(&image.with_extension("pdb")));
    assert!(reference.iter().any(|name| name == "hook"), "reference publics: {reference:?}");
    assert!(
        bald.iter().any(|name| name == "hook"),
        "bald's PDB has no public for the /ALTERNATENAME alias `hook` (lld-link's has): {bald:?}"
    );
}
