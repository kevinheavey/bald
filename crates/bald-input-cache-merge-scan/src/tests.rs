use super::*;
use bald_binary_read::endian::{ByteOrder, Le};

#[test]
fn encoded_blob_records_the_offset_table_width() {
    static OFFSETS: [u8; 36] = [0; 36];
    static FRAGS: [u8; 28] = [0; 28];
    for hashed2 in [false, true] {
        let secs = [MergeScanSec {
            shndx: bald_input_types::SectionId::from_u32(7),
            nfrags: 1,
            offsets: &OFFSETS,
            frags: &FRAGS,
            hashed2,
        }];
        let plan = MergeScanEncodePlan::new(&secs).unwrap();
        let mut short = vec![0; plan.encoded_len() - 1];
        assert!(plan.encode_into(&mut short).is_none());
        let mut blob = vec![0; plan.encoded_len()];
        plan.encode_into(&mut blob).unwrap();
        assert_eq!(Le::get_at::<u32>(&blob, 0), 1);
        let flag = if hashed2 { MERGE_SCAN_HASHED2 } else { 0 };
        assert_eq!(Le::get_at::<u32>(&blob, 4), OFFSETS.len() as u32 | flag);
    }
}
