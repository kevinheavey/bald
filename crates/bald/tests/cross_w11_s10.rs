#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, readelf_stdout, tools_available};

/// Both fields start aligned in their input section. A two-byte prefix
/// misaligns only the word, while a one-byte prefix misaligns both.
#[test]
fn sparc64_dynamic_fields_use_their_final_alignment() {
    if !tools_available(&["clang", "llvm-readelf"]) {
        return;
    }
    let t = TestDir::new();
    let assemble = |name, src: &str| clang_object(&t.path(name), src, &["-target", "sparc64-linux-gnu", "-fno-pic"]);
    let fields = assemble("fields.s", ".data\n.word x+4\n.half y+2\n");
    for (prefix, word, half) in
        [(4, "R_SPARC_32", "R_SPARC_16"), (2, "R_SPARC_UA32", "R_SPARC_16"), (1, "R_SPARC_UA32", "R_SPARC_UA16")]
    {
        let pad = assemble("pad.s", &format!(".data\n.space {prefix}\n"));
        let lib = t.path("fields.so");
        bald_ok(&lib, &["-shared"], &[&pad, &fields]);
        let records = readelf_stdout(&["-rW"], &lib);
        for (symbol, kind) in [("x", word), ("y", half)] {
            assert!(
                records.lines().any(|line| {
                    let cols: Vec<_> = line.split_whitespace().collect();
                    matches!(cols.as_slice(), [_, _, ty, _, name, ..] if *ty == kind && *name == symbol)
                }),
                "prefix {prefix}: {records}"
            );
        }
    }
}
