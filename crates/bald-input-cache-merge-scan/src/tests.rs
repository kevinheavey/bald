use super::*;
use bald_binary_read::endian::{ByteOrder, Le};

#[test]
fn encoded_blob_records_the_offset_table_width() {
    let mut offsets = [0u8; 36];
    let (long, order, frags) = ([[3u8; 8]], [[5u8; 2]], [[7u8; 20]]);
    let section = bald_input_types::SectionId::from_u32(7);
    let row =
        |offsets, hashed2| MergeScanSec { shndx: section, offsets, long: &long, order: &order, frags: &frags, hashed2 };
    assert!(MergeScanEncodePlan::new(&[row(&[0; 36], false)]).is_none());
    offsets[32..].copy_from_slice(&1u32.to_ne_bytes());
    for hashed2 in [false, true] {
        let secs = [row(&offsets, hashed2)];
        assert!(MergeScanEncodePlan::new(&[MergeScanSec { order: &[], ..secs[0] }]).is_none());
        let plan = MergeScanEncodePlan::new(&secs).unwrap();
        let mut short = vec![0; plan.encoded_len() - 1];
        assert!(plan.encode_into(&mut short).is_none());
        let mut blob = vec![0; plan.encoded_len()];
        plan.encode_into(&mut blob).unwrap();
        assert_eq!(Le::get_at::<u32>(&blob, 0), 1);
        let flag = if hashed2 { MERGE_SCAN_HASHED2 } else { 0 };
        assert_eq!(Le::get_at::<u32>(&blob, 4), size_of_val(&offsets) as u32 | flag);
        assert_eq!(Le::get_at::<u32>(&blob, 12), 1);
        assert_eq!(Le::get_at::<u32>(&blob, 16), 1);
        assert_eq!(&blob[20..56], &offsets);
        assert_eq!((&blob[56..64], &blob[64..66], &blob[66..86]), (&long[0][..], &order[0][..], &frags[0][..]));
        assert_eq!(&blob[86..], [0, 0], "the next section starts aligned");
    }
}

#[test]
fn sections_are_indexed_as_a_walk_finds_them() {
    // Out of order, one twice, and the last one cut short.
    let of = |(section, frags, long): (u32, u32, usize)| {
        let offsets = [0, 0, frags].map(u32::to_ne_bytes).concat();
        (section, offsets, vec![[1u8; 8]; long], vec![[2u8; 2]; frags as usize], vec![[3u8; 20]; frags as usize])
    };
    let tables = [(9, 3, 1), (4, 0, 0), (7, 1, 0), (4, 2, 2), (1, 5, 0), (2, 9, 0)].map(of);
    let sections: Vec<_> = (tables.iter())
        .map(|(section, offsets, long, order, frags)| MergeScanSec {
            shndx: bald_input_types::SectionId::from_u32(*section),
            offsets,
            long,
            order,
            frags,
            hashed2: true,
        })
        .collect();
    let plan = MergeScanEncodePlan::new(&sections).unwrap();
    let mut blob = vec![0; plan.encoded_len()];
    plan.encode_into(&mut blob).unwrap();
    blob.truncate(plan.encoded_len() - 4);
    let mut walk = Vec::new();
    let mut off = 8;
    while let Some((record, end)) = records::record_at(&blob, off, 12) {
        let row = &sections[walk.len()];
        assert_eq!(&blob[record.offsets.0..record.offsets.1], row.offsets);
        assert_eq!(&blob[record.long.0..record.long.1], row.long.as_flattened());
        assert_eq!(&blob[record.order.0..record.order.1], row.order.as_flattened());
        assert_eq!(&blob[record.frags.0..record.frags.1], row.frags.as_flattened());
        walk.push((record.section, off));
        off = end;
    }
    assert_eq!(walk.iter().map(|&(section, _)| section).collect::<Vec<_>>(), [9, 4, 7, 4, 1]);
    let starts = records::starts(&blob, 12);
    for section in 0..12 {
        let indexed = starts.get(starts.partition_point(|&(indexed, _)| indexed < section));
        let walked = walk.iter().find(|&&(walked, _)| walked == section);
        assert_eq!(indexed.filter(|&&(indexed, _)| indexed == section), walked);
    }
}
