use bald_pe_names::Spelling;

fn spelled(name: &[u8], i386: bool, gnu: bool, demangle: bool) -> String {
    Spelling { i386, gnu, demangle }.name(name).into_owned()
}

#[test]
fn gnu_diagnostics_demangle_with_the_target_prefix_and_honor_no_demangle() {
    assert_eq!(spelled(b"_Z7missingi", false, true, true), "missing(int)");
    assert_eq!(spelled(b"__Z7missingi", true, true, true), "missing(int)");
    assert_eq!(spelled(b"__Z7missingi", true, true, false), "__Z7missingi");
    assert_eq!(spelled(b"_plain", true, true, true), "_plain");
}

#[test]
fn lld_diagnostics_show_an_import_pointer_as_its_declaration() {
    assert_eq!(spelled(b"__imp__Z7missingi", false, false, true), "__declspec(dllimport) missing(int)");
    assert_eq!(spelled(b"__imp__Z7missingi", false, false, false), "__imp__Z7missingi");
    assert_eq!(spelled(b"__imp_plain", false, false, true), "__imp_plain");
}
