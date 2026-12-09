use bald_pe_auto_export::filter::AutoExportFilter;

#[test]
fn a_symbol_set_excludes_exactly_what_its_list_does() {
    let symbols: Vec<String> = (0..100).map(|i| format!("hidden_{i}")).collect();
    let set = symbols.iter().map(|name| name.as_bytes().to_vec()).collect();
    for i386 in [false, true] {
        for lld in [false, true] {
            let listed = AutoExportFilter { symbols: &symbols, i386, lld, ..Default::default() };
            let hashed = AutoExportFilter { symbol_set: Some(&set), ..listed };
            for name in ["hidden_7", "_hidden_7", "hidden_100", "_shown", "shown", "hidden_", "_hidden_99"] {
                assert_eq!(
                    hashed.allows("user.o", name.as_bytes()),
                    listed.allows("user.o", name.as_bytes()),
                    "{name} (i386 {i386}, lld {lld})"
                );
            }
        }
    }
}
