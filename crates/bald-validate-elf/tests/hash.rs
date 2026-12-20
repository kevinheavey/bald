//! The Lean checks cover the one-bucket case. Here the callback observes
//! the order of two buckets and, for GNU, a nontrivial first row.
use bald_validate_elf::hash::{check_gnu, check_sysv};
use std::cell::RefCell;

fn encode(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

#[test]
fn sysv_remembers_marks_across_buckets() {
    let seen = RefCell::new(Vec::new());
    let name = |i: usize| {
        seen.borrow_mut().push(i);
        [b"\0", b"a", b"b", b"c"][i].as_slice()
    };
    // Even bucket 2, odd bucket 3 -> 1. The null row has no successor.
    let mut words = [2, 4, 2, 3, 0, 0, 0, 1];
    assert_eq!(check_sysv(&encode(&words), 4, name), Ok(()));
    assert_eq!(seen.take(), [2, 3, 1]);

    words[5] = 2;
    assert_eq!(check_sysv(&encode(&words), 4, name), Err("invalid or repeated SysV hash row"));
    assert_eq!(seen.take(), [2, 3, 1]);
    words[4] = 3;
    assert_eq!(check_sysv(&encode(&words), 4, name), Err("invalid SysV hash null chain"));
    assert!(seen.take().is_empty());
}

#[test]
fn gnu_uses_wire_indices_and_requires_every_probe() {
    let seen = RefCell::new(Vec::new());
    let name = |i: usize| {
        seen.borrow_mut().push(i);
        [b"a", b"c", b"b"][i - 4].as_slice()
    };
    let mask = (1 << 24) | (1 << 6) | (1 << 7) | (1 << 8);
    let mut words = [2, 4, 1, 6, mask, 0, 4, 6, 177670, 177673, 177671];
    assert_eq!(check_gnu(&encode(&words), 4..7, name), Ok(()));
    assert_eq!(seen.take(), [4, 5, 6]);

    // Remove only the low probe of the last symbol in the other bucket.
    words[4] ^= 1 << 7;
    assert_eq!(check_gnu(&encode(&words), 4..7, name), Err("GNU bloom filter excludes symbol"));
    assert_eq!(seen.take(), [4, 5, 6]);
    words[6] = 3;
    assert_eq!(check_gnu(&encode(&words), 4..7, name), Err("GNU bucket precedes hashed rows"));
    assert!(seen.take().is_empty());
    let truncated = &encode(&words)[..43];
    assert_eq!(check_gnu(truncated, 4..7, name), Err("invalid GNU hash dimensions"));
    assert!(seen.take().is_empty());
}
