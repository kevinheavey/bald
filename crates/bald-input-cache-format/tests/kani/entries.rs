// The wire layout is independent of the decoder's field constants.
mod entry_proofs {
    use super::{CacheEntryRecord, region_path};

    const BASE: usize = 248 + 1026 * 8;
    const WIDTH: usize = 152;
    const END: usize = BASE + 2 * WIDTH;

    #[kani::proof]
    fn two_records_require_the_entire_wire_range() {
        let index: usize = kani::any();
        let len = kani::any_where(|n: &usize| *n <= END);
        let data = [0u8; END];
        let decoded = CacheEntryRecord::decode_at(&data[..len], index);
        let start = BASE as u128 + index as u128 * WIDTH as u128;
        assert!(decoded.is_some() == (start + WIDTH as u128 <= len as u128));
        if let Some(entry) = decoded {
            assert!(entry.wire_offset as u128 == start);
        }
        kani::cover!(len == END && index == 1, "complete second record");
        kani::cover!(len == END - 1 && index == 1, "cut in trailing padding");
        kani::cover!(index == usize::MAX, "index overflow");
    }

    // Vary every bit in both candidate records. The independent reference
    // starts at the selected record, never using the decoder's wire offset.
    #[kani::proof]
    fn selected_record_matches_every_field() {
        let mut data = [0u8; END];
        let a: [u8; WIDTH] = kani::any();
        let b: [u8; WIDTH] = kani::any();
        data[BASE..BASE + WIDTH].copy_from_slice(&a);
        data[BASE + WIDTH..].copy_from_slice(&b);
        let second: bool = kani::any();
        let record = if second { CacheEntryRecord::decode_at(&data, 1) } else { CacheEntryRecord::decode_at(&data, 0) }
            .unwrap()
            .record;
        let raw = if second { &b } else { &a };
        let short = |i: usize| u32::from_le_bytes(raw[i..i + 4].try_into().unwrap());
        let long = |i: usize| u64::from_le_bytes(raw[i..i + 8].try_into().unwrap());
        assert!(record.path_offset as u64 == long(0));
        assert!(record.path_len == short(8) as usize);
        assert!(record.size == long(16));
        assert!(record.mtime_ns == long(24));
        assert!(record.stamp == short(12));
        assert!(record.symbol_count == short(32));
        assert!(record.first_global == short(36));
        assert!(record.string_table_len == u64::from(short(40)));
        assert!(record.metadata_offset as u64 == long(48));
        assert!(record.symbol_table_hash == long(56));
        assert!(record.metadata_count == short(64) as usize);
        assert!(record.signature_offset as u64 == long(72));
        assert!(record.signature_count == short(80) as usize);
        assert!(record.section_lengths_offset as u64 == long(88));
        assert!(record.section_lengths_count == short(96) as usize);
        assert!(record.gc_precompute_offset as u64 == long(104));
        assert!(record.gc_precompute_len == short(112) as usize);
        assert!(record.merge_scan_offset as u64 == long(120));
        assert!(record.merge_scan_len == short(128) as usize);
        assert!(record.patch_offset as u64 == long(136));
        assert!(record.patch_len == short(144) as usize);
        kani::cover!(second && a[0] != b[0], "second record has distinct path");
        kani::cover!(!second && a[144] != b[144], "first record has distinct patch");
    }

    #[kani::proof]
    fn cache_path_matches_wide_endpoint() {
        let (offset, len): (usize, usize) = kani::any();
        let data: [u8; 32] = kani::any();
        let path = region_path(&data, offset, len);
        let end = offset as u128 + len as u128;
        assert!(path.is_some() == (end <= 32));
        if let Some(bytes) = path {
            assert!(bytes.len() == len);
            assert!(bytes.as_ptr() == data[offset..].as_ptr());
        }
        kani::cover!(offset == 32 && len == 0, "empty final path");
        kani::cover!(end > usize::MAX as u128, "path endpoint overflow");
    }
}
