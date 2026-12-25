use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_types::{ArchiveSymbols, DefinitionSlots};
use bald_pe_extract_weak::WeakInputs;
use bald_test_support_par::par;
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
    assert_eq!(names.intern(b"weak"), 0);
    let definers = [Some((1, 8))];
    let generated = DefinitionSlots::derive(&[3, 4], 5, |slot| slot == 4).unwrap();
    let early_generated = DefinitionSlots::derive(&[3, 2], 5, |slot| slot == 2).unwrap();
    let extra = DefinitionSlots::derive(&[3, 4, 4], 5, |slot| slot == 4).unwrap();
    assert_eq!(generated.as_slice(), [3, 0]);
    assert_eq!(
        DefinitionSlots::derive(&[3, 5], 5, |s| {
            assert!(s < 5);
            false
        })
        .err(),
        Some(5)
    );
    let inputs = WeakInputs::new(&objects, &summaries, &generated, &[3, 4]).unwrap();
    assert_eq!(par(|par| inputs.definitions(par, &definers, &mut names)), [0]);
    let early = WeakInputs::new(&objects, &summaries, &early_generated, &[3, 2]).unwrap();
    assert!(par(|par| early.definitions(par, &definers, &mut names)).is_empty());
    assert!(WeakInputs::new(&objects, &summaries[..1], &generated, &[3, 4]).is_none());
    assert!(WeakInputs::new(&objects, &summaries, &generated, &[3]).is_none());
    assert!(WeakInputs::new(&objects, &summaries, &extra, &[3, 4]).is_none());
}
