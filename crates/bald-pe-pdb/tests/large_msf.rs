//! The MSF container of a PDB too large for one free page map page.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_pdb_msf_write::write::build_msf;

const BLOCK: usize = 4096;

#[test]
fn large_msf_preserves_streams_and_free_page_maps() {
    bald_test_support_par::par(|par| {
        // Cross both the first reserved FPM interval (16 MiB) and the
        // capacity of one FPM page (128 MiB). Every payload page is distinct.
        let mut stream = vec![0xa5; 129 * 1024 * 1024 + 17];
        for (i, page) in stream.chunks_mut(BLOCK).enumerate() {
            Le::put_at(page, 0, i as u32);
        }
        let pdb = build_msf(par, &[stream.clone()]).unwrap();
        let read = |at| Le::get_at::<u32>(&pdb, at) as usize;
        let count = read(40);
        let directory_size = read(44);
        let mut directory = Vec::new();
        for i in 0..directory_size.div_ceil(BLOCK) {
            let block = read(read(52) * BLOCK + i * 4);
            assert!(!matches!(block % BLOCK, 1 | 2));
            directory.extend_from_slice(&pdb[block * BLOCK..(block + 1) * BLOCK]);
        }
        let dir = |at| Le::get_at::<u32>(&directory, at) as usize;
        assert_eq!(dir(0), 1);
        assert_eq!(dir(4), stream.len());
        for (i, expected) in stream.chunks(BLOCK).enumerate() {
            let block = dir(8 + 4 * i);
            assert!(!matches!(block % BLOCK, 1 | 2));
            assert_eq!(&pdb[block * BLOCK..block * BLOCK + expected.len()], expected);
        }
        // Read each FPM as a discontiguous bit stream, like an MSF reader.
        for slot in [1, 2] {
            for bit in 0..count.next_multiple_of(BLOCK * 8) {
                let page = slot + (bit / (BLOCK * 8)) * BLOCK;
                let value = pdb[page * BLOCK + (bit % (BLOCK * 8)) / 8] & (1 << (bit % 8));
                assert_eq!(value == 0, bit < count, "allocation bit {bit}");
            }
        }
    })
}
