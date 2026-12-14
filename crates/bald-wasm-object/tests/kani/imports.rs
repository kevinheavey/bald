#[kani::proof]
#[kani::unwind(3)]
fn got_discovery_never_resolves_a_type_index() {
    use relocations::{Narrow, Representation, Wide};

    // Either representation can contain both type and symbol references.
    // Keep the type and symbol domains independent even when they overlap.
    let (symbols, types, index): (u32, u32, u32) = kani::any();
    let kind: u8 = kani::any();
    kani::assume(index < if kind == 6 { types } else { symbols });
    let wide: bool = kani::any();
    let records = if wide {
        Wide::finish(vec![Wide::encode(kind, 0, index, kani::any()).unwrap()])
    } else {
        Narrow::finish(vec![Narrow::encode(kind, 0, index, i64::from(kani::any::<i32>())).unwrap()])
    };
    let object: usize = kani::any();
    let target: Ref = kani::any();
    let mut lookup = None;
    let mut result = None;
    for rel in records.slice(0..1) {
        result = rel.resolve_got_function(object, |r| {
            lookup = Some(r);
            target
        });
    }
    // Observe even lookups whose result the caller would discard.
    assert!(kind != 6 || lookup.is_none());
    let table_address = kind == 2 || kind == 19;
    let global_index = kind == 7 || kind == 13;
    let needs_symbol = table_address || global_index;
    assert!(lookup == needs_symbol.then_some((object, index as usize)));
    assert!(result == needs_symbol.then_some(target));

    kani::cover!(kind == 6 && index >= symbols && wide, "wide type beyond symbol table");
    kani::cover!(kind == 6 && index >= symbols && !wide, "compact type beyond symbol table");
    kani::cover!(kind == 6 && index < symbols, "type numerically aliases a symbol");
    kani::cover!(table_address && result.is_some(), "table address resolved");
    kani::cover!(global_index && lookup != result, "global redirected to a different symbol");
    kani::cover!(kind == 0 && lookup.is_none(), "direct call bypasses the GOT");
}
