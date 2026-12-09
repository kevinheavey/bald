use super::{CacheEntryRecord, CacheHeader, DecodedCacheEntry, rd_u64};

#[test]
fn entry_codec_preserves_the_existing_wire_layout() {
    let data_offset = CacheHeader::data_offset(1).unwrap();
    let mut data = vec![0u8; data_offset + 64];
    let entry = CacheEntryRecord {
        path_offset: data_offset,
        path_len: 9,
        size: 101,
        mtime_ns: 202,
        stamp: 212,
        symbol_count: 303,
        first_global: 4,
        string_table_len: 505,
        metadata_offset: data_offset + 8,
        symbol_table_hash: 606,
        metadata_count: 7,
        signature_offset: data_offset + 16,
        signature_count: 8,
        section_lengths_offset: data_offset + 24,
        section_lengths_count: 9,
        gc_precompute_offset: data_offset + 32,
        gc_precompute_len: 10,
        merge_scan_offset: data_offset + 40,
        merge_scan_len: 11,
        patch_offset: data_offset + 48,
        patch_len: 12,
    };
    let entry_offset = entry.encode_at(&mut data, 0).unwrap();

    assert_eq!(
        CacheEntryRecord::decode_at(&data, 0),
        Some(DecodedCacheEntry { wire_offset: entry_offset, record: entry })
    );
    assert_eq!(rd_u64(&data, entry_offset + 24), Some(entry.mtime_ns));
}
