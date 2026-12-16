use bald_input_types::SymbolValue;
use bald_resolve_types::{Definition, DynamicSource, Global, StrongReference};

#[test]
fn waived_strong_references_never_take_weak_branch_semantics() {
    let mut symbol = Global::undefined(b"callee");
    let mut value = SymbolValue::ZERO;
    assert!(symbol.is_unbound_weak(value));
    symbol.set_strong_ref(Some(StrongReference::Forced));
    assert!(symbol.is_undefined_weak(value));
    assert!(!symbol.is_unbound_weak(value));
    symbol.def = Definition::Dynamic { source: DynamicSource::UNRESOLVED, sym_type: 2, size: 0, weak: true };
    assert!(!symbol.is_unbound_weak(value));
    symbol.set_strong_ref(None);
    assert!(symbol.is_unbound_weak(value));
    value = SymbolValue::resolved(0x1000);
    assert!(!symbol.is_unbound_weak(value));
}

#[test]
fn packed_references_reserve_three_values_before_the_first_file() {
    use bald_input_types::FileId;
    let mut symbol = Global::undefined(b"callee");
    let last = StrongReference::MAX_FILES - 1;
    assert_eq!(last, (u32::MAX - 3) as usize);
    for reference in [
        None,
        Some(StrongReference::Forced),
        Some(StrongReference::Expression),
        Some(StrongReference::File(FileId::from_u32(0))),
        Some(StrongReference::File(FileId::from_usize_unchecked(last))),
    ] {
        symbol.set_strong_ref(reference);
        assert_eq!(symbol.strong_ref(), reference);
    }
}

#[test]
fn an_unresolved_dynamic_import_has_no_provider() {
    let dynamic = |source| Definition::Dynamic { source, sym_type: 2, size: 0, weak: true };
    assert!(dynamic(DynamicSource::UNRESOLVED).unprovided());
    assert!(!dynamic(DynamicSource::provider(bald_input_types::DsoId::from_u32(0))).unprovided());
    assert!(Definition::WeakUndef.unprovided());
    assert!(Definition::DeferredUndef.unprovided());
    assert!(!Definition::LinkerDefined.unprovided());
}
