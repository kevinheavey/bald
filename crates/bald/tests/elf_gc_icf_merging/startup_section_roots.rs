//! Which constructor, destructor and similarly named sections nothing refers
//! to survive `--gc-sections`, by name and by type, as in GNU ld and LLD.

use bald_test_support_host_tools::asm_links::AsmLinks;
use std::collections::BTreeSet;
use std::fmt::Write;

const NAMES: [&str; 24] = [
    ".init",
    ".init.x",
    ".fini",
    ".fini.x",
    ".init_array",
    ".init_array.200",
    ".fini_array",
    ".fini_array.200",
    ".fini_arrayx",
    ".preinit_array",
    ".preinit_array.1",
    ".ctors",
    ".ctors.1",
    ".ctorsx",
    ".dtors",
    ".dtors.1",
    ".dtorsx",
    ".jcr",
    ".jcr.1",
    ".tm_clone_table",
    ".note.x",
    ".data.x",
    ".data.rel.ro.x",
    "custom",
];

#[test]
fn startup_sections_are_roots_by_the_references_rules() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    for kind in ["progbits", "init_array", "fini_array", "preinit_array", "note"] {
        let mut source = String::new();
        for (at, name) in NAMES.into_iter().enumerate() {
            // The assembler fixes these two sections' type.
            let code = matches!(name, ".init" | ".fini");
            if code && kind != "progbits" {
                continue;
            }
            let flags = if code { "ax" } else { "aw" };
            writeln!(source, ".section {name},\"{flags}\",@{kind}\nroot{at}: .quad 1").unwrap();
        }
        let object = t.obj(kind, &source);
        for [reference, bald] in t.pairs() {
            let kept = |linker| {
                t.link_ok(linker, &["--gc-sections", "entry.o", &object]);
                let symbols = t.symbols();
                let kept = NAMES.into_iter().enumerate().filter(|(at, _)| symbols.contains_key(&format!("root{at}")));
                kept.map(|(_, name)| name).collect::<BTreeSet<_>>()
            };
            assert_eq!(kept(&bald), kept(&reference), "{kind}: {}", bald.display());
        }
    }
}
