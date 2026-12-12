use super::{Endian, Entry, records};
fn one(wide: bool) {
    let mut data: [u8; 24] = kani::any();
    let n = usize::from(kani::any::<u8>() % 25);
    let big: bool = kani::any();
    if wide {
        data[..4].fill(255);
    }
    let read4 = |at: usize| {
        let bytes = data[at..at + 4].try_into().unwrap();
        if big { u32::from_be_bytes(bytes) } else { u32::from_le_bytes(bytes) }
    };
    let read8 = |at: usize| {
        let bytes = data[at..at + 8].try_into().unwrap();
        if big { u64::from_be_bytes(bytes) } else { u64::from_le_bytes(bytes) }
    };
    let initial = read4(0);
    if !wide {
        kani::assume(initial != u32::MAX);
    }
    let mut it = records(&data[..n], if big { Endian::Big } else { Endian::Little });
    let first = it.next();
    if n < 4 {
        let zero = data[..n].iter().all(|&b| b == 0);
        assert_eq!(first.is_none(), zero);
        if !zero {
            assert!(first.unwrap().is_err());
        }
        assert!(it.next().is_none());
        return;
    }
    if initial == 0 {
        assert!(matches!(first, Some(Ok(Entry::Terminator { offset: 0 }))));
        assert_eq!(it.offset, 4);
        if n >= 8 && read4(4) == 0 {
            assert!(matches!(it.next(), Some(Ok(Entry::Terminator { offset: 4 }))));
        }
        return;
    }
    let (prefix, id, len) = if wide { (12, 8, read8(4)) } else { (4, 4, u64::from(initial)) };
    let valid = len >= id && u128::from(len) + prefix <= n as u128;
    assert_eq!(first.unwrap().is_ok(), valid);
    if let Ok(Entry::Record(r)) = first.unwrap() {
        assert_eq!(r.offset(), 0);
        assert_eq!(r.end(), prefix as usize + len as usize);
        assert_eq!(r.id(), if wide { read8(12) } else { u64::from(read4(4)) });
        assert_eq!(r.body().len(), (len - id) as usize);
        assert_eq!(it.offset, r.end());
        kani::cover!(r.end() == n && big, "exact big-endian extent");
    } else {
        assert!(!valid);
        assert!(it.next().is_none());
    }
}
#[kani::proof]
#[kani::unwind(5)]
fn dwarf32() {
    one(false);
}
#[kani::proof]
#[kani::unwind(5)]
fn dwarf64() {
    one(true);
}
