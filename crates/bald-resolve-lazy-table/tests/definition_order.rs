use bald_resolve_lazy_table::{Definition, raise_definition_state};
use std::sync::atomic::AtomicU8;

#[test]
fn ordered_definition_updates_settle_only_the_right_demands() {
    let levels = [Definition::None, Definition::Weak, Definition::Common, Definition::Real];
    for old in levels {
        for new in levels {
            let byte = AtomicU8::new(old as u8);
            raise_definition_state(&byte, new);
            let state = Definition::load(&byte);
            assert_eq!(state, old.max(new));
            assert_eq!(state.needs_provider(false), state == Definition::None);
            assert_eq!(state.needs_provider(true), state != Definition::Real);
        }
    }
}
