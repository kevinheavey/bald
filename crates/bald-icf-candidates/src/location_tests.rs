use super::{CandidateIds, CandidateLocations, InputSectionId};
use rayon::prelude::*;

#[test]
fn retained_ordinals_keep_their_sections_and_optional_fingerprints() {
    bald_test_support_par::par(|par| {
        let mut locations = CandidateLocations {
            ids: CandidateIds { starts: vec![0, 3, 4], ids: vec![u32::MAX; 6] },
            counts: vec![0; 3],
            order: vec![],
            fingerprints: vec![],
            lsda_indexes: vec![Default::default(); 3],
            eh_frames: vec![vec![]; 3],
            dependents: vec![vec![]; 3],
        };
        assert_eq!(locations.retained(par).len(), 0);
        locations.ids.ids = vec![u32::MAX, 0, 1, u32::MAX, u32::MAX, 2];
        locations.counts = vec![2, 0, 1];
        locations.order = [(0, 1), (0, 2), (2, 1)].map(|(f, s)| InputSectionId::from_usize_unchecked(f, s)).to_vec();
        let prices = [17, 0, 11];
        for priced in [false, true] {
            if priced {
                locations.fingerprints.extend(prices);
            }
            let rows: Vec<_> = locations.retained(par).with_max_len(1).collect();
            assert_eq!(rows.len(), 3);
            for (i, row) in rows.iter().enumerate() {
                assert_eq!(row.id.index(), i);
                assert_eq!(row.section, locations.order()[i]);
                assert_eq!(locations.ids().get(row.section), Some(row.id));
                assert_eq!(row.fingerprint, priced.then_some(prices[i]));
            }
        }
    });
}

/// Checked by Miri: the words of a mapped table are written while shared.
#[test]
fn a_mapped_target_table_takes_shared_writes() {
    use std::sync::atomic::Ordering::{Acquire, Release};
    let targets = super::GlobalTargets::new(1 << 17);
    assert_eq!(targets.words().len(), 1 << 17);
    assert!(targets.mapped.is_some());
    let last = targets.words().len() - 1;
    std::thread::scope(|scope| {
        scope.spawn(|| targets.words()[last].store(7, Release));
        targets.words()[0].store(5, Release);
    });
    assert_eq!([0, 1, last].map(|word| targets.words()[word].load(Acquire)), [5, 0, 7]);
}
