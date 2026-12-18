use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC, Placement, ScanTargets};

#[test]
fn targets_preserve_sections_and_sentinels_during_offset_assignment() {
    let expected = [DROPPED, MERGE_SEC, EH_FRAME_SEC, OutputSectionId::from_u32(72).into()];
    let mut rows = expected.map(|out_sec| Placement { out_sec, offset: u64::MAX });
    let files = [&mut [][..], rows.as_mut_slice()];
    // SAFETY: the files live through the join and the only writes are to offsets.
    let views = unsafe { ScanTargets::during_layout(&files) };
    assert_eq!(views[0].get(0), None);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for i in views[1].indices() {
                assert_eq!(views[1].get(i), Some(expected[i]));
            }
            assert_eq!(views[1].get(expected.len()), None);
            assert_eq!(views[1].get(usize::MAX), None);
        });
        for (i, _) in expected.iter().enumerate() {
            files[1][i].offset = i as u64;
        }
    });
    let view = ScanTargets::new(files[1]);
    assert_eq!(view.indices(), 0..expected.len());
    for (i, target) in expected.into_iter().enumerate() {
        assert_eq!(view.get(i), Some(target));
    }
}

#[test]
fn zeroed_placement_is_a_dropped_section_at_offset_zero() {
    use bytemuck::Zeroable;
    assert_eq!(size_of::<Placement>(), 12);
    assert_eq!(align_of::<Placement>(), 4);
    let Placement { out_sec, offset } = Placement::zeroed();
    assert_eq!(out_sec, DROPPED);
    assert_eq!(offset, 0);
}
