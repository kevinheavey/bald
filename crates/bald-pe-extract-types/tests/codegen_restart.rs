use bald_llvm_lto_types::ModuleMetadata;
use bald_pe_driver_lto::lto::summary;
use bald_pe_extract_types::ExtractionCache;
use std::sync::Arc;

#[test]
fn codegen_restart_does_not_replay_optional_includes_satisfied_by_selected_ir() {
    let metadata = ModuleMetadata {
        adapter_symbols_ordered: false,
        triple: b"x86_64-pc-windows-msvc".to_vec(),
        linker_options: Vec::new(),
        symbols: vec![
            (b"plugin_name".to_vec(), 0x1900),
            (b"weak_plugin".to_vec(), 0x1b00),
            (b"common_plugin".to_vec(), 0x1a00),
            (b"future_plugin".to_vec(), 0x400),
        ],
    };
    let bytes = summary(0x8664, &metadata).unwrap();
    let object = Arc::new(bald_coff::CoffObject::parse("selected-bitcode.obj", &bytes).unwrap());
    let mut cache = ExtractionCache::default();
    cache.optional_roots = ["plugin_name", "weak_plugin", "common_plugin", "future_plugin", "absent_plugin"]
        .into_iter()
        .map(|name| name.as_bytes().to_vec())
        .collect();
    cache.reset_after_lto(&[object], &[], |_| false);
    assert_eq!(cache.optional_roots, [b"future_plugin".to_vec(), b"absent_plugin".to_vec()]);
    cache.reset();
    assert_eq!(cache.optional_roots, [b"future_plugin".to_vec(), b"absent_plugin".to_vec()]);
}

#[test]
fn the_lazy_object_at_offset_zero_is_distinct_from_a_direct_object() {
    use bald_pe_extract_types::{ArchiveSymbols, SymbolCache, direct_object_key};
    let mut cache = SymbolCache::default();
    for (offset, symbol) in [(0, 1), (8, 2)] {
        cache.insert((4, offset), Arc::new(ArchiveSymbols { defined: vec![symbol], ..Default::default() }));
    }
    cache.insert(direct_object_key(4), Arc::new(ArchiveSymbols { defined: vec![3], ..Default::default() }));
    assert_eq!(cache.summary((4, 0)).unwrap().defined, [1]);
    assert_eq!(cache.summary((4, 8)).unwrap().defined, [2]);
    assert_eq!(cache.summary(direct_object_key(4)).unwrap().defined, [3]);
}
