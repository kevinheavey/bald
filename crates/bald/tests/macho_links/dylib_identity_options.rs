use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_macho::image::LC_ID_DYLIB;

#[test]
fn dylib_versions_default_to_zero() {
    let Some(t) = crate::support::lld_pairs() else { return };
    let obj = t.asm("arm64", ".text\n.globl _api\n_api: ret\n");
    for (flags, versions) in
        [(&[][..], (0, 0)), (&["-current_version", "2.3", "-compatibility_version", "1.2"][..], (0x20300, 0x10200))]
    {
        for image in t.both("arm64", &[&obj], &[&["-dylib"][..], flags].concat()) {
            let id = image.commands(LC_ID_DYLIB)[0];
            assert_eq!((Le::get_at::<u32>(id, 16), Le::get_at::<u32>(id, 20)), versions, "{flags:?}");
        }
    }
}

#[test]
fn conflicting_export_and_version_options_are_refused() {
    let Some(t) = crate::support::lld_pairs() else { return };
    let obj = t.asm("arm64", ".text\n.globl _main\n_main: ret\n");
    let names = t.write("names.txt", "_main\n");
    let names = names.to_str().unwrap();
    for flags in [
        &["-dylib", "-exported_symbols_list", names, "-unexported_symbol", "_other"][..],
        &["-dylib", "-no_exported_symbols", "-unexported_symbols_list", names],
        &["-dylib", "-exported_symbol", "_main", "-unexported_symbol", "_other"],
        &["-bundle", "-current_version", "bad"],
        &["-compatibility_version", "bad"],
    ] {
        t.both_fail("arm64", &[&obj], flags);
    }
}
