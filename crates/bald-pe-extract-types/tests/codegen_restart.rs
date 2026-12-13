use bald_llvm_lto_types::ModuleMetadata;
use bald_pe_driver_lto::lto::summary;
use bald_pe_extract_types::{ExtractionCache, MemberKey};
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
        cache.insert(
            MemberKey::new((4, offset)).unwrap().object_key(),
            Arc::new(ArchiveSymbols { defined: vec![symbol], ..Default::default() }),
        );
    }
    cache.insert(direct_object_key(4), Arc::new(ArchiveSymbols { defined: vec![3], ..Default::default() }));
    assert_eq!(cache.summary(MemberKey::start_lib(4).object_key()).unwrap().defined, [1]);
    assert_eq!(cache.summary(MemberKey::new((4, 8)).unwrap().object_key()).unwrap().defined, [2]);
    assert_eq!(cache.summary(direct_object_key(4)).unwrap().defined, [3]);
}

#[test]
fn retained_members_exclude_direct_inputs_and_preserve_selection_order() {
    use bald_pe_extract_types::direct_object_key;
    assert_eq!(size_of::<MemberKey>(), size_of::<(usize, u64)>());
    let mut bytes = [0; 20];
    bytes[..2].copy_from_slice(&0x8664u16.to_le_bytes());
    let object = || Arc::new(bald_coff::CoffObject::parse("test.obj", &bytes).unwrap());
    let (direct, first, second, speculative) = (object(), object(), object(), object());
    let mut cache = ExtractionCache::default();
    cache.objects.insert(direct_object_key(4), direct.clone());
    cache.objects.insert(MemberKey::start_lib(4).object_key(), first.clone());
    cache.objects.insert(MemberKey::new((4, 8)).unwrap().object_key(), second.clone());
    cache.objects.insert(MemberKey::new((4, 16)).unwrap().object_key(), speculative);
    cache.reset_after_lto(&[second, direct, first], &[], |_| true);
    let locations: Vec<_> = cache.retained_native_members.iter().map(|(member, _)| member.location()).collect();
    assert_eq!(locations, [(4, 8), (4, 0)]);
}

#[test]
fn object_keys_preserve_the_cache_layout_and_hash_and_exclude_the_sentinel() {
    use bald_pe_extract_types::{ObjectKey, direct_object_key};
    use std::hash::BuildHasher as _;
    type Raw = (usize, u64);
    assert_eq!(size_of::<ObjectKey>(), size_of::<Raw>());
    assert_eq!(align_of::<ObjectKey>(), align_of::<Raw>());
    assert_eq!(size_of::<Option<MemberKey>>(), size_of::<Option<Raw>>());
    let hash = rustc_hash::FxBuildHasher;
    for slot in [0usize, 37, usize::MAX] {
        let direct = direct_object_key(slot);
        assert_eq!(hash.hash_one(direct), hash.hash_one((slot, u64::MAX)));
        assert!(direct.member().is_none());
        assert!(MemberKey::new((slot, u64::MAX)).is_none());
        for offset in [0, 8, u64::MAX - 1] {
            let member = MemberKey::new((slot, offset)).unwrap();
            assert_eq!(member.location(), (slot, offset));
            assert_eq!(member.object_key().member(), Some(member));
            assert_ne!(member.object_key(), direct);
            assert_eq!(hash.hash_one(member.object_key()), hash.hash_one((slot, offset)));
        }
    }
}
