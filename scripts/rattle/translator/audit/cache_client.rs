//! Run the release cache checker with an independent write-and-resize model.
use bald_input_cache_check::{
    blob_check, blob_identity, fields_check, key_check, read_revision, revision_bytes, rewritten_blob_check,
    rewritten_file_check, table_check, table_check_seed,
};
use std::num::NonZeroU128;

fn revisions() {
    for value in [0, 1, 1u128 << 64, (1u128 << 127) + 7, u128::MAX] {
        let revision = NonZeroU128::new(value);
        let encoded = revision_bytes(revision);
        assert_eq!(encoded[..16], value.to_le_bytes());
        assert_eq!(encoded[16..], (!value).to_le_bytes());
        assert_eq!(read_revision(&encoded), Some(revision));
        for i in 0..32 {
            assert!(read_revision(&encoded[..i]).is_none());
            for change in 1..=255u8 {
                let mut damaged = encoded;
                damaged[i] ^= change;
                assert!(read_revision(&damaged).is_none());
            }
        }
        let mut long = encoded.to_vec();
        long.push(0);
        assert!(read_revision(&long).is_none());
        println!("revision {value}");
    }
}

fn keys<const N: usize>(words: [u64; N]) {
    let mut raw = Vec::new();
    for word in &words {
        raw.extend_from_slice(&word.to_le_bytes());
    }
    let seed = key_check(&words);
    assert_eq!(seed, blob_check(&raw));
    let tables: [&[u8]; 5] = [b"globals", b"signatures", &raw, b"gc", b"merges"];
    let mut check = seed;
    for table in tables {
        check = check.rotate_left(5) ^ blob_check(table);
    }
    assert_eq!(table_check(&raw, tables), check);
    assert_eq!(table_check_seed(seed, tables), check);
    let fields = fields_check([tables[0], tables[2], tables[4]]);
    assert_eq!(
        fields,
        ((0x91e1_0da5u32.rotate_left(7) ^ blob_check(tables[0])).rotate_left(7) ^ seed).rotate_left(7)
            ^ blob_check(tables[4])
    );
    println!("keys {N} {seed} {check} {fields}");
}

fn patch(old: &[u8], n: usize, index: usize, writes: &[(u64, Vec<u8>)]) {
    let mut file = old.to_vec();
    for (at, bytes) in writes {
        let start = *at as usize;
        let end = start + bytes.len();
        file.resize(file.len().max(end), 0);
        file[start..end].copy_from_slice(bytes);
    }
    file.resize(n, 0);
    let expected = blob_check(&file);
    assert_eq!(rewritten_file_check(old, writes, n as u64), Some(expected));
    let changes = writes.iter().map(|(at, bytes)| (*at as usize + 43, bytes.as_slice()));
    let check = rewritten_blob_check(old, 43, changes);
    let valid = writes.iter().all(|(at, bytes)| *at as usize + bytes.len() <= old.len());
    assert_eq!(check.is_some(), valid);
    if n == old.len() && valid {
        assert_eq!(check, Some(expected));
    }
    let value = check.unwrap_or(0);
    println!("file {} {n} {index} {expected} {valid} {value}", old.len());
}

fn main() {
    run_integration_tests();
    revisions();
    keys([]);
    keys([1, u64::MAX]);
    let mut words = [0u64; 1026];
    for i in 0..words.len() {
        words[i] = (i as u64).wrapping_mul(0xd1c4_7228_fa0b_0137);
    }
    keys(words);
    for len in [0usize, 1, 4, 16, 17, 64, 128, 239, 240, 241, 255, 256, 257, 511, 1024, 1025, 4096, 65536] {
        let data: Vec<_> = (0..len).map(|i| (i * 13 + i / 7 + 27) as u8).collect();
        let (id, check) = blob_identity(&data);
        assert_eq!(check, blob_check(&data));
        println!("identity {len} {} {check}", id.get());
        let mid = (len / 2) as u64;
        let end = len as u64;
        let options: [Vec<(u64, Vec<u8>)>; 7] = [
            vec![],
            vec![(end, vec![])],
            vec![(mid, vec![1; 65])],
            vec![(mid + 4, vec![3; 13]), (mid, vec![8; 8]), (mid + 4, vec![2; 2])],
            vec![(end + 4123, vec![7; 4131]), (3, vec![]), (0, vec![9; 32])],
            vec![(mid + 32, vec![31; 19]), (mid, vec![27; 32])],
            (0..72).rev().map(|i| (i * 13, vec![i as u8; 11])).collect(),
        ];
        for n in [0, len / 2, len, len + 1, len + 4096, len + 8255] {
            for (index, writes) in options.iter().enumerate() {
                patch(&data, n, index, writes);
            }
        }
    }
}
