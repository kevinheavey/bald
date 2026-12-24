use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_type_stream::{stream, stream_after};
use bald_codeview_types::Records;

/// `count` LF_POINTER records, enough to cross several 8 KiB blocks.
fn records(count: u32) -> Records {
    let mut records = Records::default();
    for i in 0..count {
        let mut record = vec![0; 12];
        Le::put_at::<u16>(&mut record, 0, 10);
        Le::put_at::<u16>(&mut record, 2, 0x1002);
        Le::put_at::<u32>(&mut record, 4, 0x74 + i % 7);
        Le::put_at::<u32>(&mut record, 8, 0x1000c + i);
        records.push(&record).unwrap();
    }
    records
}

#[test]
fn appended_streams_keep_old_hashes_and_match_a_full_rebuild() {
    bald_test_support_par::par(|par| {
        let (_, old_hashes) = stream(par, records(2000), 7).unwrap();
        let full = stream(par, records(3500), 7).unwrap();
        assert_eq!(stream_after(par, records(3500), 7, 2000, &old_hashes).unwrap(), full);
        // Hashes that do not belong to the kept records are recomputed.
        assert_eq!(stream_after(par, records(3500), 7, 2000, &old_hashes[..12]).unwrap(), full);
    });
}
