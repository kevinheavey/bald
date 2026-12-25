use bald_input_types::InputSectionId;
use bald_layout_placement::{Deletions, InputOffset, RebaseKind, RelaxedOffset, SectionDels};

#[test]
fn long_jumps_either_way_match_the_stateless_mapping() {
    // 200 four-byte deletions, one every 16 bytes.
    let dels = SectionDels::try_new((0..200).map(|i| (i * 16 + 4, 4)).collect()).unwrap();
    let mut cursor = dels.remapper();
    // Two ascending runs, as a file lists `.L` labels then `L0^A` ones.
    let offsets = (0..3200).step_by(7).chain((0..3200).step_by(13)).chain([3199, 0, 3199, 17]);
    for off in offsets {
        assert_eq!(cursor.remap(InputOffset(off)).0, dels.remap(InputOffset(off)).get(), "offset {off}");
    }
}

#[test]
fn padding_boundaries_collapse_deleted_interiors_monotonically() {
    let section = SectionDels::try_new(vec![(0, 4), (20, 4), (28, 6)]).unwrap();
    assert_eq!(section.remap_boundary(InputOffset(22)).get(), 16);
    assert_eq!(section.remap_boundary(InputOffset(24)).get(), 16);
    assert_eq!(section.remap_boundary(InputOffset(30)).get(), 20);
    let offsets: Vec<_> = (0..40).map(|at| section.remap_boundary(InputOffset(at)).get()).collect();
    assert!(offsets.windows(2).all(|pair| pair[0] <= pair[1]));
    assert_eq!(section.remap_boundary(InputOffset(40)).get(), 26);
}

#[test]
fn checked_deletions_refuse_overlap_and_overflow() {
    for ranges in [vec![(4, 4), (6, 2)], vec![(8, 2), (4, 2)], vec![(u32::MAX, 1)]] {
        assert!(SectionDels::try_with_rebase(ranges, vec![]).is_none());
    }
    let section = SectionDels::try_with_rebase(vec![(4, 4), (8, 2)], vec![]).unwrap();
    assert_eq!(section.remap(InputOffset(12)).get(), 6);
}

#[test]
fn streaming_offsets_match_random_access_at_boundaries_and_backtracks() {
    for ranges in [vec![], vec![(4, 4)], vec![(0, 2), (4, 4), (8, 4), (20, 0), (24, 8)]] {
        let section = SectionDels::try_with_rebase(
            ranges,
            vec![(2, RebaseKind::RiscvGp), (8, RebaseKind::RiscvTp), (24, RebaseKind::RiscvGp)],
        )
        .unwrap();
        for interleave in 0..3 {
            let mut cursor = section.remapper();
            let offsets =
                (0..40).flat_map(|x| [x, x]).chain((0..40).rev()).chain([32, 1, 24, 8, 0, 100, u32::MAX as u64 + 3, 8]);
            for off in offsets {
                // Remap-only consumers may interleave with relocation queries.
                if interleave == 1 {
                    assert_eq!(cursor.remap(InputOffset(off / 2)).0, section.remap(InputOffset(off / 2)).get());
                } else if interleave == 2 {
                    assert_eq!(
                        cursor.remap_deleted(InputOffset(off / 2)),
                        (section.remap(InputOffset(off / 2)), section.deleted_at(off / 2))
                    );
                }
                assert_eq!(
                    cursor.remap_deleted(InputOffset(off)),
                    (section.remap(InputOffset(off)), section.deleted_at(off))
                );
                assert_eq!(
                    cursor.relocation(InputOffset(off)),
                    (section.remap(InputOffset(off)), section.deleted_at(off), section.rebased(off)),
                    "offset {off}"
                );
            }
        }
    }
}
#[test]
fn register_rewrites_do_not_change_layout() {
    let id = InputSectionId::from_usize_unchecked(0, 1);
    let mut deletions = Deletions::default();
    assert!(!deletions.changes_size());
    deletions.insert(id, SectionDels::try_with_rebase(vec![], vec![(0, RebaseKind::RiscvGp)]).unwrap());
    assert!(!deletions.is_empty());
    assert!(!deletions.changes_size());
    assert!(matches!(deletions.relaxed(id, &[0; 8]), std::borrow::Cow::Borrowed(_)));
    deletions.insert(id, SectionDels::try_new(vec![(4, 4)]).unwrap());
    assert!(deletions.changes_size());
}

#[test]
fn totals_match_materialized_lengths() {
    let id = InputSectionId::from_usize_unchecked(0, 1);
    let bytes = [0; 32];
    for ranges in [vec![], vec![(0, 32)], vec![(0, 2), (4, 0), (8, 4), (30, 2)]] {
        let mut deletions = Deletions::default();
        deletions.insert(id, SectionDels::try_new(ranges).unwrap());
        assert_eq!(deletions.relaxed(id, &bytes).len(), 32 - deletions.total(id) as usize);
    }
}

#[test]
fn rejects_invalid_ranges_before_publishing_totals() {
    for ranges in [vec![(4, 4), (6, 2)], vec![(8, 1), (4, 1)], vec![(u32::MAX, 1)]] {
        assert!(SectionDels::try_new(ranges).is_none());
    }
}

#[test]
fn invalid_tail_does_not_replace_an_existing_edit() {
    let mut deletions = Deletions::default();
    let id = InputSectionId::from_u32(0, 1);
    deletions.insert(id, SectionDels::try_new(vec![(1, 2)]).unwrap());
    assert!(deletions.try_insert_unreached(id, vec![(u32::MAX, 1)]).is_none());
    assert_eq!(deletions.ranges(id), &[(1, 2)]);
    assert!(deletions.moves_symbols());
}

#[test]
fn wide_offsets_do_not_alias_edits() {
    use RebaseKind::{RiscvGp, RiscvTp};
    let d = SectionDels::try_with_rebase(vec![(8, 4)], vec![(24, RiscvTp), (16, RiscvGp), (16, RiscvGp)]).unwrap();
    assert_eq!(d.rebased(16), Some(RiscvGp));
    assert_eq!(d.rebased(24), Some(RiscvTp));
    assert!(SectionDels::try_with_rebase(vec![], vec![(8, RiscvGp), (8, RiscvTp)]).is_none());
    for off in [(1u64 << 32) + 8, (1u64 << 32) + 16] {
        assert!(!d.deleted_at(off));
        assert_eq!(d.rebased(off), None);
        assert_eq!(d.remapper().relocation(InputOffset(off)), (RelaxedOffset(off - 4), false, None));
    }
}

#[test]
fn earliest_edit_includes_rebased_sites_before_or_without_deletions() {
    use RebaseKind::{RiscvGp, RiscvTp};
    let rebases = [(u32::MAX, RiscvTp), (16, RiscvGp), (16, RiscvGp)];
    for (deletions, sites, first) in [
        (vec![], vec![], None),
        (vec![], rebases.to_vec(), Some(16)),
        (vec![], vec![rebases[0]], Some(u64::from(u32::MAX))),
        (vec![(20, 4)], vec![], Some(20)),
        (vec![(20, 4)], rebases.to_vec(), Some(16)),
        (vec![(2, 4), (20, 4)], rebases.to_vec(), Some(2)),
        (vec![(0, 0), (20, 4)], vec![], Some(0)),
    ] {
        let edits = SectionDels::try_with_rebase(deletions, sites).unwrap();
        assert_eq!(edits.first_edit(), first.map(InputOffset));
        for off in (0..28).chain([u64::from(u32::MAX), 1 << 32, u64::MAX]) {
            let inspect = edits.first_edit().is_some_and(|start| off >= start.0);
            assert_eq!(inspect && edits.erased(off), edits.erased(off));
        }
    }
}
