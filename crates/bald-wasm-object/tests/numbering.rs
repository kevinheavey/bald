use bald_wasm_object::numbering::{Inputs, Numbered};
use bald_wasm_object::object::Object;
use bald_wasm_types::types::Types;

fn object(name: &'static str, types: &[u8]) -> Object<'static> {
    let mut object = Object { name: name.into(), ..Object::default() };
    object.type_info.read(types).unwrap();
    object
}

#[test]
fn equal_length_recursive_rows_keep_their_owners_across_inactive_inputs() {
    let recursive = &[1, 0x4e, 2, 0x5f, 1, 0x63, 1, 0, 0x5f, 1, 0x63, 0, 0];
    let signatures = &[2, 0x60, 0, 0, 0x60, 1, 0x7f, 0];
    let objects =
        vec![object("a", recursive), object("unused", signatures), object("b", signatures), object("c", recursive)];
    let mut types = Types::default();
    let numbered = Numbered::intern(objects, &[true, false, true, true], &mut types).unwrap();
    let inputs = numbered.view();
    assert_eq!(inputs.objects()[2].name, "b");
    assert_eq!(inputs.rows(), &[vec![0, 1], vec![], vec![2, 3], vec![0, 1]]);
    assert_eq!(types.groups().len(), 3);
    assert_eq!(size_of::<Inputs<'_, '_>>(), size_of::<(&[Object<'_>], &[Vec<u32>])>());
}

#[test]
fn flat_permutation_preserves_owner_order() {
    let objects = vec![object("a", &[1, 0x60, 0, 0]), object("b", &[1, 0x60, 1, 0x7f, 0])];
    let mut numbered = Numbered::intern(objects, &[true, true], &mut Types::default()).unwrap();
    let mut layout = numbered.for_layout();
    layout.renumber(&[1, 0]);
    let inputs = layout.view();
    assert_eq!(inputs.objects()[0].name, "a");
    assert_eq!(inputs.rows(), &[vec![1], vec![0]]);
}

#[test]
fn incomplete_activity_is_rejected_before_interning() {
    let mut types = Types::default();
    assert!(Numbered::intern(vec![object("a", &[1, 0x60, 0, 0])], &[], &mut types).is_err());
    assert!(types.groups().is_empty());
}

#[test]
fn partial_selection_interns_exactly_its_borrowed_inputs_in_order() {
    let objects =
        [object("a", &[1, 0x60, 0, 0]), object("b", &[1, 0x60, 1, 0x7f, 0]), object("c", &[1, 0x60, 1, 0x7e, 0])];
    let selected = bald_wasm_object::numbering::Selected::new(&objects, &[true, false, true]).unwrap();
    let mut visits = vec![];
    let mut numbering = selected.intern(|i, o| visits.push((i, o.name.as_str()))).unwrap();
    assert_eq!(visits, [(0, "a"), (2, "c")]);
    assert_eq!(numbering.view().rows(), &[vec![0], vec![], vec![1]]);
    numbering.reorder(&[1, 0], &[1, 0]);
    assert_eq!(numbering.view().rows(), &[vec![1], vec![], vec![0]]);
    assert_eq!(numbering.groups(), &[vec![0x60, 1, 0x7e, 0], vec![0x60, 0, 0]]);
}
