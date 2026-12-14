use super::{AssignId, ObjSym, Sections};
use bald_script_early::{Defined, FactKind, SortedFacts};
use std::mem::ManuallyDrop;

// The pass reads a single name. Substitute one-entry tables for the hash
// maps, with no competing body, script or command-line definitions.
struct Table(Option<ObjSym>);
impl Table {
    fn get(&self, name: &[u8]) -> Option<&ObjSym> {
        self.0.as_ref().filter(|_| name == b"x")
    }

    fn contains_key(&self, name: &[u8]) -> bool {
        self.get(name).is_some()
    }
}

struct LayoutEnv<'a> {
    sc: &'a Sections,
    defined_at: Option<(AssignId, &'a SortedFacts)>,
    assignment: Option<&'a [u8]>,
    objsyms: Table,
    syms: Table,
    body: Table,
}
include!("../../src/defined.rs");

#[kani::proof]
#[kani::unwind(3)]
fn discarded_input_keeps_its_definition_after_the_script() {
    let (object, script, discarded, self_default): (usize, usize, bool, bool) = kani::any();
    kani::assume(object != script);
    let id = AssignId::from_u32(kani::any());
    let name = b"x".as_slice();
    let facts = SortedFacts::new(vec![Defined {
        kind: FactKind::Defined,
        assignment: Some(id),
        boundary: script,
        name: name.to_vec(),
        value: object < script,
    }]);
    // A discarded definition and an absolute zero have the same numeric
    // value. Only the latter's visibility depends on command-line order.
    let symbol = if discarded { ObjSym::Discarded } else { ObjSym::Abs(0) };
    let sc = ManuallyDrop::new(Sections::default());
    let mut env = LayoutEnv {
        sc: &sc,
        assignment: Some(if self_default { name } else { b"y" }),
        defined_at: Some((id, &facts)),
        objsyms: Table(Some(symbol)),
        syms: Table(None),
        body: Table(None),
    };
    assert!(!defined(&env, b"z"));
    let defined = defined(&env, name);
    assert!(defined == (discarded || object < script));
    assert_eq!(env.objsyms.get(name).unwrap().value(&[]), Some(0));
    // A write made in this pass overrides a negative opening observation.
    env.body = Table(Some(ObjSym::Abs(0)));
    assert!(self::defined(&env, name));
    assert!(!self::defined(&env, b"z"));
    kani::cover!(discarded && object > script && self_default, "self-default before discarded input");
    kani::cover!(discarded && object < script && !self_default, "query after discarded input");
    kani::cover!(!defined && object > script, "later absolute zero");
}
