use bald_pe_extract_types::{ArchiveSymbols, names::ArchiveNames};
use bald_pe_extract_weak::WeakInputs;
use std::sync::Arc;

#[test]
fn generated_references_arrive_after_their_original_definitions() {
    let mut bytes = [0; 20];
    bytes[..2].copy_from_slice(&0x8664u16.to_le_bytes());
    let object = Arc::new(bald_coff::CoffObject::parse("test.obj", &bytes).unwrap());
    let objects = [object.clone(), object];
    let weak = ArchiveSymbols { weak_indices: vec![0], ..Default::default() };
    weak.weak_ids.set(vec![0]).unwrap();
    let summaries = [Arc::new(weak), Arc::new(ArchiveSymbols { undefined: vec![0], ..Default::default() })];
    let mut names = ArchiveNames::default();
    let definers = [Some((1, 8))];
    let inputs = WeakInputs::new(&objects, &summaries, &[3, 0], &[3, 4]).unwrap();
    assert_eq!(inputs.definitions(&definers, &mut names), [0]);
    let early = WeakInputs::new(&objects, &summaries, &[3, 0], &[3, 2]).unwrap();
    assert!(early.definitions(&definers, &mut names).is_empty());
    assert!(WeakInputs::new(&objects, &summaries[..1], &[3, 0], &[3, 4]).is_none());
    assert!(WeakInputs::new(&objects, &summaries, &[3, 0], &[3]).is_none());
    assert!(WeakInputs::new(&objects, &summaries, &[3, 0, 0], &[3, 4]).is_none());
}
