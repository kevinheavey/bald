//! A reader given the file its bytes map reads large streams from the file,
//! and compares written pages by the hashes of those reads: both must give
//! what reading and comparing through the bytes gives.
use bald_pdb_msf::msf::Reader;
use bald_pdb_msf_write::write::build_msf_with_block_size;

#[test]
fn file_reads_and_hashed_pages_match_the_map() {
    bald_test_support_par::par(|par| {
        // A stream past the 4 MiB the parallel gather starts at, with varied bytes.
        let large: Vec<u8> = (0..(5 << 20) + 1234u32).map(|i| (i.wrapping_mul(2_654_435_761) >> 13) as u8).collect();
        let streams = vec![vec![1; 100], vec![2; 3000], large.clone(), vec![4; 9000]];
        let bytes = build_msf_with_block_size(par, &streams, 4096).unwrap();
        let path = std::env::temp_dir().join(format!("bald-msf-source-{}.pdb", std::process::id()));
        std::fs::write(&path, &bytes).unwrap();
        let file = std::fs::File::options().read(true).write(true).open(&path).unwrap();

        let mapped = Reader::new(&bytes).unwrap();
        let read = Reader::new(&bytes).unwrap().with_file(&file);
        for reader in [&read, &mapped] {
            let spare = 8192;
            let stream = reader.stream_reserving(par, 2, |_| spare).unwrap().unwrap();
            assert_eq!(stream, large);
            assert!(stream.capacity() >= large.len() + spare);
        }

        // Change a few pages, keep the rest, and grow past the old end.
        let mut changed = large.clone();
        changed[10] ^= 1;
        changed[3 << 20] ^= 1;
        changed.extend_from_slice(&[7; 10_000]);
        for update in [changed, large] {
            let updates = std::collections::BTreeMap::from([(2usize, update)]);
            let from_map = mapped.grow_streams(par, &updates, None).unwrap().unwrap();
            let from_file = read.grow_streams(par, &updates, None).unwrap().unwrap();
            assert_eq!(from_map.1, from_file.1);
            assert_eq!(from_map.0.writes, from_file.0.writes);
        }
        // A failed parallel read must not return a partially populated stream.
        file.set_len(0).unwrap();
        assert!(read.stream(par, 2).is_err());
        drop(file);
        let _ = std::fs::remove_file(&path);
    })
}
