use super::*;
use bald_test_support_incremental::crel::append_crel;

/// LLD #145851: with `-g` CREL objects and `--gdb-index`, an undefined-symbol
/// error came with a bogus "DWARF unit at offset 0x00000000 has unsupported
/// version 0" warning, because the debug info was read without applying its
/// CREL relocations.
#[test]
fn lld_145851_crel_debug_info_gives_no_bogus_dwarf_version_warning() {
    let Some(t) = host_has(&["cc", "readelf"]).then(TestDir::new) else { return };
    write(&t, "a.c", "void f(void);\nint main(void) { f(); return 0; }\n");
    tool(&t, "cc", &["-g", "-O0", "-fno-pie", "-c", "a.c", "-o", "a.o"]);
    append_crel(&t.path("a.o"));
    assert!(readelf(&t, &["-SW"], "a.o").contains("debug_info"));
    let out = link(&t, &["--gdb-index", "-e", "main", "a.o", "-o", "a.out"]);
    assert_diagnosed(&out, &["undefined symbol", "f"]);
    let text = stderr(&out);
    assert!(!text.contains("unsupported version"), "bogus DWARF warning:\n{text}");
}
