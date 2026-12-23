//! A PDB cannot name more stream data than it holds.
use bald_pdb_msf::msf::Reader;
use bald_pdb_msf_write::write::SIGNATURE;

const BLOCK: usize = 4096;

/// A file of `blocks` blocks whose one stream claims `claimed` blocks, all of them block 3.
fn repeating(blocks: usize, claimed: usize) -> Vec<u8> {
    let mut file = vec![0; blocks * BLOCK];
    let words = |file: &mut [u8], at: usize, values: &[u32]| {
        for (i, value) in values.iter().enumerate() {
            file[at + i * 4..at + i * 4 + 4].copy_from_slice(&value.to_le_bytes());
        }
    };
    file[..32].copy_from_slice(SIGNATURE);
    let directory = 8 + 4 * claimed;
    words(&mut file, 32, &[BLOCK as u32, 1, blocks as u32, directory as u32, 0, 2]);
    // The directory's blocks repeat as well: 4 for the first, 5 for the rest.
    let pages: Vec<u32> = (0..directory.div_ceil(BLOCK)).map(|i| if i == 0 { 4 } else { 5 }).collect();
    words(&mut file, 2 * BLOCK, &pages);
    words(&mut file, 4 * BLOCK, &[3; BLOCK / 4]);
    words(&mut file, 5 * BLOCK, &[3; BLOCK / 4]);
    words(&mut file, 4 * BLOCK, &[1, (claimed * BLOCK) as u32]);
    file
}

#[test]
fn streams_larger_than_the_file_are_refused() {
    assert!(Reader::new(&repeating(8, 1)).is_ok());
    // 32 KiB that claim 3.9 GB.
    for claimed in [9, 1022, 1023, 1_000_000] {
        let error = Reader::new(&repeating(8, claimed)).err().expect("repeated blocks").to_string();
        assert!(error.contains("larger than their file"), "{error}");
    }
}
