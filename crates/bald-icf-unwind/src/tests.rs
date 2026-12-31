use super::{CandidateFrames, FdeIndex, Frame};
use bald_icf_types::FdeRef;
use bald_input_types::{InputSectionId, SectionId};

fn record(ordinal: u32) -> Frame<'static> {
    Frame::Relocated(FdeRef {
        eh_shndx: SectionId::from_u32(1),
        off: ordinal,
        len: 16,
        cie_off: 0,
        cie_len: 8,
        relocations_sorted: true,
        fde_relas: (ordinal, 0),
        cie_relas: (0, 0),
    })
}

fn offset(frame: &Frame<'_>) -> u32 {
    let Frame::Relocated(fde) = frame else { panic!("expected an indexed record") };
    fde.off
}

#[test]
fn equal_sized_frame_indexes_select_the_candidates_own_file() {
    let indexes =
        [FdeIndex::new(2, vec![(0, record(7))], vec![]), FdeIndex::new(2, vec![(0, record(19))], vec![]), None];
    for (file, expected) in [(0, 7), (1, 19)] {
        let section = InputSectionId::from_u32(file, 0);
        let (frames, _, first) = CandidateFrames::lookup(&indexes, section).unwrap();
        assert_eq!(frames.section(), section);
        assert_eq!(offset(&first[0]), expected);
        let (other, _, _) = CandidateFrames::lookup(&indexes, InputSectionId::from_u32(1 - file, 0)).unwrap();
        let ((_, left), (_, right)) = frames.pair(&other, &indexes).unwrap();
        assert_eq!(offset(&left[0]), expected);
        assert_ne!(offset(&left[0]), offset(&right[0]));
        let (empty, _, _) = CandidateFrames::lookup(&indexes, InputSectionId::from_u32(file, 1)).unwrap();
        assert_eq!(empty.span, 1..1);
        let ((_, terminal), _) = empty.pair(&frames, &indexes).unwrap();
        assert!(terminal.is_empty());
    }
    assert!(CandidateFrames::lookup(&indexes, InputSectionId::from_u32(2, 0)).is_none());
}

#[test]
fn cached_span_must_fit_its_own_index() {
    let section = SectionId::from_u32(0);
    let first = FdeIndex::new(1, vec![(0, record(1)), (0, record(2))], vec![]).unwrap();
    let second = FdeIndex::new(1, vec![(0, record(3))], vec![]).unwrap();
    let span = first.span(section);
    assert_eq!(first.checked_records(&span).unwrap().len(), 2);
    assert!(second.checked_records(&span).is_none());
    assert!(second.checked_records(&(1..1)).unwrap().is_empty());
}

#[test]
fn dense_ranges_preserve_sparse_sections_and_stable_duplicate_record_order() {
    for (count, keys) in [
        (0, vec![]),
        (16, vec![]),
        (1, vec![0, 0, 0]),
        (16, vec![8, 2, 2, 8, 1, 15, 2]),
        (65_537, vec![65_536, 1, 65_536, 0]),
    ] {
        let map = keys.iter().enumerate().map(|(i, &s)| (s, record(i as u32))).collect();
        let index = FdeIndex::new(count, map, Vec::new()).unwrap();
        let mut prefix = 0;
        for section in 0..count + 3 {
            let expected: Vec<_> =
                keys.iter().enumerate().filter_map(|(i, &key)| (key as usize == section).then_some(i as u32)).collect();
            let span = index.span(SectionId::from_usize_unchecked(section));
            assert_eq!(span, prefix..prefix + expected.len() as u32);
            let actual: Vec<_> = index.checked_records(&span).unwrap().iter().map(offset).collect();
            assert_eq!(actual, expected);
            prefix = span.end;
        }
        assert_eq!(prefix as usize, keys.len());
    }
}

#[test]
fn out_of_domain_dense_keys_are_rejected_without_narrowing_them() {
    assert!(FdeIndex::new(16, vec![(u32::MAX, record(0))], Vec::new()).is_none());
}
