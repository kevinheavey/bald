//! Fields of custom sections that name a discarded COMDAT copy, or the
//! optional `__tls_base`, compared with wasm-ld.

use crate::harness::{BALD, LLD, W, p};
use bald_test_support_wasm_reader::section;

/// Two units define COMDAT `grp`, whose local `loc_fn` the second copy's
/// custom sections name; each unit has a function of its own.
fn comdat_unit(t: &W, unit: u32, custom: &str) -> std::path::PathBuf {
    let source = format!(
        "\t.section .text.grp_fn,\"G\",@,grp,comdat\n\t.hidden grp_fn\n\t.globl grp_fn\n\t.type grp_fn,@function\n\
         grp_fn:\n\t.functype grp_fn () -> (i32)\n\ti32.const {unit}\n\tend_function\n\
         \t.section .text.loc_fn,\"G\",@,grp,comdat\n\t.type loc_fn,@function\n\
         loc_fn:\n\t.functype loc_fn () -> (i32)\n\ti32.const 1{unit}\n\tend_function\n\
         \t.section .text.main{unit},\"\",@\n\t.globl main{unit}\n\t.type main{unit},@function\n\
         main{unit}:\n\t.functype main{unit} () -> (i32)\n\tcall grp_fn\n\tend_function\n{custom}"
    );
    t.asm(&format!("comdat{unit}"), &source)
}

/// A discarded local in `.debug_ranges` takes the -2 tombstone, through a
/// partial link as in a direct one, rather than a (0, 0) pair that would
/// end the list before the second unit's range.
#[test]
fn partial_links_tombstone_debug_fields_of_discarded_locals() {
    let Some(t) = W::new() else { return };
    let ranges = |unit| {
        format!(
            "\t.section .debug_ranges,\"\",@\n\t.int32 loc_fn\n\t.int32 loc_fn+4\n\t.int32 main{unit}\n\t.int32 main{unit}+4\n\t.int32 0\n\t.int32 0\n"
        )
    };
    let (a, b) = (comdat_unit(&t, 1, &ranges(1)), comdat_unit(&t, 2, &ranges(2)));
    let flags = ["--no-entry", "--export-all"];
    let direct = t.path("direct.wasm");
    t.run_ok(LLD, &[&flags[..], &[p(&a), p(&b), "-o", p(&direct)]].concat());
    let expected = section(&std::fs::read(&direct).unwrap(), 0, ".debug_ranges");
    assert_eq!(&expected[24..32], &[0xfe, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff]);
    let partial = t.path("partial.o");
    t.run_ok(BALD, &["-r", p(&a), p(&b), "-o", p(&partial)]);
    for linker in [BALD, LLD] {
        let out = t.path(&format!("relinked-{linker:?}.wasm"));
        t.run_ok(linker, &[&flags[..], &[p(&partial), "-o", p(&out)]].concat());
        assert_eq!(section(&std::fs::read(&out).unwrap(), 0, ".debug_ranges"), expected, "{linker:?}");
    }
}

/// A function offset in a section other than DWARF names the copy the link
/// kept, as in wasm-ld; DWARF keeps describing the copy it came with.
#[test]
fn non_debug_function_offsets_follow_resolution() {
    let Some(t) = W::new() else { return };
    let custom = |unit| {
        format!(
            "\t.section .debug_info,\"\",@\n\t.int32 grp_fn\n\t.int32 main{unit}\n\t.section .custom_section.mysec,\"\",@\n\t.int32 grp_fn\n"
        )
    };
    let (a, b) = (comdat_unit(&t, 1, &custom(1)), comdat_unit(&t, 2, &custom(2)));
    let [bald, lld] = [BALD, LLD].map(|linker| {
        let out = t.path(&format!("offsets-{linker:?}.wasm"));
        t.run_ok(linker, &["--no-entry", "--export-all", p(&a), p(&b), "-o", p(&out)]);
        section(&std::fs::read(&out).unwrap(), 0, "mysec")
    });
    assert_eq!(bald, lld);
}

/// Without garbage collection wasm-ld defines its optional `__tls_base`
/// for an input that names it, here only a TLS variable's location.
#[test]
fn ungarbage_collected_tls_debug_locations_keep_tls_base() {
    let Some(t) = W::new() else { return };
    let object = t.obj(
        "tls_debug",
        "_Thread_local int tv = 5;\nint main(void) { return 0; }\n",
        &["-g", "-matomics", "-mbulk-memory"],
    );
    let [bald, lld] = [BALD, LLD].map(|linker| {
        let out = t.path(&format!("tls-{linker:?}.wasm"));
        t.run_ok(linker, &["--no-entry", "--export=main", "--no-gc-sections", p(&object), "-o", p(&out)]);
        section(&std::fs::read(&out).unwrap(), 0, ".debug_info")
    });
    assert_eq!(bald, lld);
}
