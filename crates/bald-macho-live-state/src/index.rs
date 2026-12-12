use bald_macho_input::MachoObject;
use bald_macho_names::{NameTable, ObjectNames, ObjectNamesBuilder};
pub fn names(objects: &[MachoObject]) -> (NameTable<'static>, ObjectNames) {
    let mut names = NameTable::default();
    let mut object_names =
        ObjectNamesBuilder::with_capacity(objects.len(), objects.iter().map(|object| object.symbols.len()).sum());
    for object in objects {
        let mut row = object_names.start_object();
        for symbol in &object.symbols {
            row.push(names.intern_unchecked(object.sym_name(symbol)));
        }
    }
    (names, object_names.finish())
}
