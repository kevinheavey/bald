use bald_input_types::{InputSectionId, SectionFold};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::{DROPPED, Placement, Placements, apply_folds};
const LIMIT: u64 = 1 << 32;

#[test]
fn copies_have_independent_offset_tables() {
    let mut row = Placements::dropped(5);
    let out_sec = OutputSectionId::from_u32(7).into();
    let offsets = [LIMIT - 2, LIMIT - 1, LIMIT, LIMIT + 1, u64::MAX];
    for (i, &offset) in offsets.iter().enumerate() {
        row.set(i, Placement { out_sec, offset });
    }
    assert!(row.get(5).is_none());
    for (p, offset) in row.iter().zip(offsets) {
        assert_eq!((p.out_sec, p.offset), (out_sec, offset));
    }
    let other = row.clone();
    for (i, offset) in offsets.into_iter().enumerate() {
        row.set_offset(i, 77);
        assert_eq!((row.at(i).offset, other.at(i).offset), (77, offset));
        let changed = u64::MAX - 7 - i as u64;
        row.set_offset(i, changed);
        assert_eq!((row.at(i).offset, other.at(i).offset), (changed, offset));
    }
}

#[test]
fn small_rows_decode_without_a_side_table() {
    let small = LIMIT - 2;
    let mut row = Placements::dropped(2);
    row.set_offset(1, small);
    assert_eq!((row.at(0).offset, row.at(1).offset), (0, small));
    assert_eq!(row.slot(1).unwrap().low, u32::MAX - 1);
}

#[test]
fn folded_sections_inherit_another_files_wide_offset() {
    // Exercise both sides of the parallel fold threshold.
    for n in [1, 16384, 16385] {
        let folds: Vec<_> =
            (0..n).map(|i| SectionFold::new(InputSectionId::from_u32(1, i), InputSectionId::from_u32(0, 0))).collect();
        let n = n as usize;
        for offset in [LIMIT - 2, LIMIT - 1, LIMIT + 11, u64::MAX] {
            let mut rows = [Placements::dropped(1), Placements::dropped(n + 1)];
            let out_sec = OutputSectionId::from_u32(5).into();
            rows[0].set(0, Placement { out_sec, offset });
            bald_test_support_par::par(|p| apply_folds(p, &mut rows, &folds));
            for p in rows[1].iter().take(n) {
                assert_eq!((p.out_sec, p.offset), (out_sec, offset));
            }
            assert_eq!(rows[1].target(n), DROPPED);
        }
    }
}
