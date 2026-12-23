//! The public binding, move and export checks of a re-placing patch.
use bald_wasm_object::object::Object;
use bald_wasm_replace_check::{binding, moved};
use bald_wasm_replace_selection::BindingStrength;
use bald_wasm_replace_facts::adds_exports;
use bald_wasm_replace_state::State;
use hashbrown::{HashMap, HashSet};

#[test]
fn placed_strength_controls_precedence() {
    assert_eq!(binding(Some((3, BindingStrength::Strong)), || unreachable!()), Some(3));
    assert_eq!(binding(Some((3, BindingStrength::Weak)), || Some(4)), Some(4));
    assert_eq!(binding(Some((3, BindingStrength::Weak)), || None), Some(3));
}

#[test]
fn moved_targets_exclude_the_import_prefix() {
    use bald_wasm_replace_check::indices::{BodyIndex, FunctionIndex, TableSlot};
    assert_eq!(size_of::<(FunctionIndex, BodyIndex)>(), size_of::<(u32, u32)>());
    let run = |exports, table| {
        moved(
            &exports,
            &table,
            3,
            &State::default(),
            &HashSet::new(),
            [("f", Some(BodyIndex(1)), Some(BodyIndex(8)))].into_iter(),
        )
    };
    let m = run(HashSet::new(), HashMap::new()).unwrap();
    assert_eq!(m[&FunctionIndex(4)], BodyIndex(8));
    assert!(run([4].into_iter().collect(), HashMap::new()).is_err());
    assert!(run(HashSet::new(), [(FunctionIndex(4), TableSlot(0))].into_iter().collect()).is_err());
}

#[test]
fn pulled_exports_respect_visibility_and_retention() {
    let mut object = Object {
        symbols: vec![bald_wasm_object::object::Symbol {
            kind: 0,
            name: "f",
            flags: 4,
            index: 0,
            offset: 0,
            size: 0,
            alignment: 0,
        }],
        ..Object::default()
    };
    let mut opts = bald_wasm_options::Options { export_dynamic: true, ..Default::default() };
    assert!(!adds_exports(&object, &opts));
    opts.export_if_defined.push("f".into());
    assert!(adds_exports(&object, &opts));
    for (flags, result) in [(2, false), (0x82, true), (0x22, true), (0x10, false)] {
        object.symbols[0].flags = flags;
        assert_eq!(adds_exports(&object, &opts), result);
    }
}
