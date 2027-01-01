//! Exercise the selected COFF key, comparator and packer with preordered
//! inputs. The application driver separately covers the real parallel sort.
use coff_core::{compare, name_key, pack, reversed_cmp};
use std::cmp::Ordering;

fn check(tag: u8) {
    // Input is ascending by reversed bytes, with duplicates and proper
    // suffixes. Beyond eight common bytes all the numeric keys collide.
    let mut tail = Vec::new();
    for i in 0..usize::from(tag) {
        tail.push([0xff, b'A', b'B', 128, 1, tag, 254][i % 7]);
    }
    let heads: [&[u8]; 8] = [b"", b"\x01", b"\x01\x01", b"\x01\x80", b"\xff", &[tag, 255], &[tag, 255], &[tag, 255]];
    let mut table = vec![0; 4];
    let mut keys = Vec::new();
    let mut names = Vec::new();
    for head in heads {
        let mut word = head.to_vec();
        word.extend_from_slice(&tail);
        keys.push(name_key(&word, table.len(), names.len()));
        table.extend_from_slice(&word);
        table.push(0);
        names.push(word);
    }
    let end = table.len() as u32;
    table[..4].copy_from_slice(&end.to_le_bytes());
    for i in 0..names.len() {
        for j in 0..names.len() {
            let a = &names[i];
            let b = &names[j];
            let expected = a.iter().rev().cmp(b.iter().rev());
            assert_eq!(reversed_cmp(a, b), expected);
            assert_eq!(compare(&table, &keys[i], &keys[j]), expected.reverse());
            if i < j {
                assert_ne!(expected, Ordering::Greater);
            }
            if tag >= 8 {
                assert_eq!(keys[i].0, keys[j].0);
            }
        }
    }
    keys.reverse();
    let (packed, offsets) = pack(&table, keys);
    assert_eq!(offsets.len(), names.len());
    assert_eq!(&packed[..4], &[0; 4]);
    for i in 0..names.len() {
        let at = offsets[i] as usize;
        let name = &names[i];
        assert_eq!(&packed[at..at + name.len()], name.as_slice());
        assert_eq!(packed[at + name.len()], 0);
    }
    assert_eq!(offsets[4], offsets[5] + 1);
    assert_eq!(offsets[5], offsets[6]);
    assert_eq!(offsets[6], offsets[7]);
    assert_eq!(offsets[0], offsets[2] + 2);
    println!("{tag} {packed:?} {offsets:?}");
}

fn main() {
    for tag in 1..=255u8 {
        check(tag);
    }
}
