//! Segments keep naming their sections when empty ones are dropped.
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::Segment;
use bald_layout_segment_numbers::renumber_segments;

#[test]
fn segments_follow_the_sections_that_stay() {
    let ids = |list: &[u32]| list.iter().map(|&id| OutputSectionId::from_u32(id)).collect::<Vec<_>>();
    let segment =
        |first, last| Segment { flags: 0, first, last, vaddr: 0, paddr: 0, offset: 0, filesz: 0, memsz: 0, align: 0 };
    let before = ids(&[7, 3, 5, 1, 9, 4]);
    let ranges = |kept: &[u32]| {
        let mut segments = [segment(0, 1), segment(2, 2), segment(3, 5), segment(1, 0)];
        renumber_segments(&mut segments, &before, &ids(kept));
        segments.map(|s| (s.first, s.last))
    };
    assert_eq!(ranges(&[7, 3, 5, 1, 9, 4]), [(0, 1), (2, 2), (3, 5), (1, 0)]);
    assert_eq!(ranges(&[3, 5, 1, 4]), [(0, 0), (1, 1), (2, 3), (1, 0)]);
    assert_eq!(ranges(&[7, 3, 9]), [(0, 1), (1, 0), (2, 2), (1, 0)]);
}
