use bald_global_record::{Definition, DynamicSource, StrongReference};
use bald_global_table::Global;
use bald_input_types::SymbolValue;

#[test]
fn waived_strong_references_never_take_weak_branch_semantics() {
    let mut symbol = Global::undefined(b"callee");
    assert!(symbol.is_unbound_weak());
    symbol.set_strong_ref(Some(StrongReference::Forced));
    assert!(symbol.is_undefined_weak());
    assert!(!symbol.is_unbound_weak());
    symbol.set_def(Definition::Dynamic { source: DynamicSource::UNRESOLVED, sym_type: 2, size: 0, weak: true });
    assert!(!symbol.is_unbound_weak());
    symbol.set_strong_ref(None);
    assert!(symbol.is_unbound_weak());
    symbol.set_symbol_value(SymbolValue::resolved(0x1000));
    assert!(!symbol.is_unbound_weak());
}
