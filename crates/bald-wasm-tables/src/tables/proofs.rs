#[kani::proof]
#[kani::unwind(5)]
fn implicit_slot_preserves_aliases() {
    let table = |minimum| super::TableType { minimum, maximum: None, wide: false, element: 0x70 };
    let mut definitions = Vec::with_capacity(3);
    definitions.push(table(1));
    definitions.push(table(2));
    let legacy: bool = kani::any();
    let old: u32 = kani::any();
    kani::assume(old < 3);
    let mut refs = [0, old, old, 2];
    let inserted = if legacy {
        super::shift_definitions(1, refs.iter_mut());
        definitions.insert(0, table(0));
        1
    } else {
        definitions.push(table(0));
        3
    };
    assert_eq!(inserted, if legacy { 1 } else { 3 });
    assert_eq!(definitions[inserted as usize - 1].minimum, 0);
    assert_eq!(refs[0], 0);
    assert_eq!(refs[1], refs[2]);
    for i in 1..4 {
        let original = if i == 3 { 2 } else { old };
        if original == 0 {
            assert_eq!(refs[i], 0);
        } else {
            assert_eq!(definitions[refs[i] as usize - 1].minimum, u64::from(original));
        }
    }
    kani::cover!(legacy && old == 1, "aliases shifted after imports");
}
