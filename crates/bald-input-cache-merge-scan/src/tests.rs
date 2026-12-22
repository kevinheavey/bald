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
