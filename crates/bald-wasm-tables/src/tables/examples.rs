#[cfg(test)]
use super::Object;
use super::{INDIRECT, Import, Ref, TableType};
use crate::object::Symbol;

pub(super) fn table(minimum: u64) -> TableType {
    TableType { minimum, maximum: None, wide: false, element: 0x70 }
}

pub(super) fn imports() -> [Import<'static>; 2] {
    let import = |name| Import { name, module: "env", ty: 0 };
    [import(INDIRECT), import("t")]
}

pub(super) fn symbols() -> [Symbol<'static>; 6] {
    let symbol = |name, index| Symbol {
        name,
        kind: 5,
        flags: if index < 2 { 0x10 } else { 0 },
        index,
        alignment: 0,
        offset: 0,
        size: 0,
    };
    [symbol("a", 1), symbol("b", 1), symbol(INDIRECT, 0), symbol("c", 2), symbol("d", 2), symbol("e", 3)]
}

// An explicit indirect reference, an imported table and two definitions.
// Two distinct symbols for the import and for the first definition each
// name a single table. A second, symbol-less object can pin the ABI table.
#[cfg(test)]
pub(super) fn inputs(legacy: bool) -> [Object<'static>; 2] {
    let object = Object {
        tables: imports().into(),
        table_types: vec![table(0), table(1), table(2), table(3)],
        symbols: symbols().into(),
        ..Object::default()
    };
    let mut pin = Object::default();
    if legacy {
        pin.tables.push(Import { module: "env", name: INDIRECT, ty: 0 });
        pin.table_types.push(table(0));
    }
    [object, pin]
}

pub(super) fn references(import: bool, count: usize) -> &'static [Ref] {
    const ALL: [Ref; 6] = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)];
    &ALL[if import { 0 } else { 2 }..[3, 5, 6][count]]
}

#[test]
fn implicit_table_with_real_maps() {
    for legacy in [false, true] {
        for imported in [false, true] {
            for count in 0..=2 {
                let objects = inputs(legacy);
                let refs = references(imported, count);
                let indirect = Some((false, table(0)));
                let layout = super::Tables::layout(&objects, refs, &[vec![], vec![]], None, indirect, false).unwrap();
                assert_eq!(layout.values.len(), refs.len());
                let pinned = legacy && !imported;
                let implicit = if pinned { 0 } else { count + usize::from(imported) };
                assert_eq!(layout.indirect, Some(implicit as u32));
                let tables: Vec<_> = layout
                    .imports
                    .iter()
                    .map(|(_, t)| t.minimum)
                    .chain(layout.definitions.iter().map(|t| t.minimum))
                    .collect();
                for &r in refs {
                    assert_eq!(tables[layout.values[&r] as usize], u64::from(objects[r.0].symbols[r.1].index));
                }
            }
        }
    }
}
