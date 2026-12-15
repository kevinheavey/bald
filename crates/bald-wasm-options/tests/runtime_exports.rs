use bald_wasm_options::{RuntimeExport, SyntheticGlobal};
use std::collections::BTreeSet;

#[test]
fn runtime_exports_use_lexical_order_for_borrowed_lookups() {
    let exports = BTreeSet::from([
        RuntimeExport::InitTls,
        RuntimeExport::Global(SyntheticGlobal::TlsBase),
        RuntimeExport::IndirectTable,
    ]);
    assert!(exports.contains("__tls_base"));
    assert_eq!(
        exports.into_iter().map(RuntimeExport::name).collect::<Vec<_>>(),
        ["__indirect_function_table", "__tls_base", "__wasm_init_tls"]
    );
}
