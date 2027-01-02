use bald_layout_bin_chunks::{ChunkId, Classes, FileMergeId, PackedClass, SecClass};
use bald_layout_bin_serial::runs::place_class;
use bald_layout_merge_types::{MergeMapId, OutputSectionId};
use bald_layout_placement::{DROPPED, EH_FRAME_SEC};

#[test]
fn places_wide_and_narrow_classes_in_the_same_slots() {
    const LIMIT: u64 = 1 << 32;
    let mut classes = Classes::dropped(8);
    let output = OutputSectionId::from_u32(19);
    let starts = [(output, 8), (output, 0)];
    for (i, rel) in [0, LIMIT - 9, LIMIT - 1, LIMIT + 7, u64::MAX].into_iter().enumerate() {
        let chunk = ChunkId::from_u32(u32::from(i == 4));
        classes.set(i, PackedClass::new(SecClass::Normal { chunk, rel }));
        let SecClass::Normal { chunk: read, rel: value } = classes.get(i) else { panic!("normal section was lost") };
        assert_eq!((read.get(), value), (chunk.get(), rel));
    }
    classes.set(5, PackedClass::new(SecClass::Merge(FileMergeId::from_u32(u32::MAX))));
    classes.set(6, PackedClass::new(SecClass::EhFrame));
    let rows = classes.place((0..7).rev(), |slot| {
        place_class(slot, &starts, |id| {
            assert_eq!(id.get(), u32::MAX);
            MergeMapId::from_usize_unchecked(id.index())
        });
    });
    let offsets = [8, LIMIT - 1, LIMIT + 7, LIMIT + 15, u64::MAX];
    for (i, expected) in offsets.into_iter().enumerate() {
        let p = rows.at(i);
        assert_eq!((p.out_sec.output_section(), p.offset), (Some(output), expected));
    }
    assert_eq!(rows.at(5).merge_map().get(), u32::MAX);
    assert_eq!(rows.target(6), EH_FRAME_SEC);
    assert_eq!(rows.target(7), DROPPED);
}
