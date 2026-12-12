use super::*;
use bald_binary_read::endian::{ByteOrder, Le};

#[test]
fn encoded_blob_records_the_offset_table_width() {
    let mut offsets = [0u8; 36];
    let frags = [[7u8; 28]];
    let section = bald_input_types::SectionId::from_u32(7);
    let row = MergeScanSec { shndx: section, offsets: &offsets, frags: &frags, hashed2: false };
    assert!(MergeScanEncodePlan::new(&[row]).is_none());
    offsets[32..].copy_from_slice(&1u32.to_ne_bytes());
    for hashed2 in [false, true] {
        let secs = [MergeScanSec { shndx: section, offsets: &offsets, frags: &frags, hashed2 }];
        let plan = MergeScanEncodePlan::new(&secs).unwrap();
        let mut short = vec![0; plan.encoded_len() - 1];
        assert!(plan.encode_into(&mut short).is_none());
        let mut blob = vec![0; plan.encoded_len()];
        plan.encode_into(&mut blob).unwrap();
        assert_eq!(Le::get_at::<u32>(&blob, 0), 1);
        let flag = if hashed2 { MERGE_SCAN_HASHED2 } else { 0 };
        assert_eq!(Le::get_at::<u32>(&blob, 4), size_of_val(&offsets) as u32 | flag);
        assert_eq!(Le::get_at::<u32>(&blob, 12), 1);
        assert_eq!(&blob[56..], &frags[0]);
    }
}
