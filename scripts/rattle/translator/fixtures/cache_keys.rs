// The cache borrows its keys and owns its values. A lookup may use
// another allocation or even a key whose AsRef changes on every call.
use bald_input_cache_index::{Decision, Index};
use bstr::{BStr, BString, ByteSlice};
use std::cell::Cell;

struct Alternating<'a> {
    count: Cell<usize>,
    keys: [&'a [u8]; 2],
}

impl AsRef<[u8]> for Alternating<'_> {
    fn as_ref(&self) -> &[u8] {
        let i = self.count.get();
        self.count.set(i + 1);
        self.keys[i % 2]
    }
}

fn probe(data: [u8; 4], records: usize) {
    let other = [data[0], data[1], data[2], data[3] ^ 1];
    let index = Index::decoded(
        records,
        |pos| {
            if pos == 0 || pos == records - 1 {
                Decision::Index((&data[..], (pos, false)))
            } else if pos == 1 {
                Decision::Index((&other[..], (pos, false)))
            } else {
                Decision::Skip
            }
        },
        |(_, repeated)| *repeated = true,
    )
    .unwrap();
    assert_eq!(index.len(), 2);
    let owner = BString::from(&data[..]);
    let view: &BStr = owner.as_bstr();
    let expected = (records - 1, true);
    assert_eq!(index[&data], expected);
    assert_eq!(index[&owner], expected);
    assert_eq!(index[view], expected);
    assert!(index.contains_key(view));
    assert_eq!(index.get::<BStr>(view), Some(&expected));
    assert_eq!(index.get::<[u8]>(&other[..]), Some(&(1, false)));
    assert!(!index.contains_key::<str>("absent"));
    let mut scratch = data;
    let unique = &mut scratch[..];
    let retained = index.get(unique).unwrap();
    unique[3] ^= 1;
    assert_eq!(*retained, expected);
    assert_eq!(index.get(unique), Some(&(1, false)));
    assert_eq!(unique, &other);
    assert_eq!(index.get(&owner), Some(&expected));
    assert!(index.get(&data[..3]).is_none());
    assert!(!index.contains_key("absent"));
    let temporary = {
        let key = other.to_vec();
        &index[&key]
    };
    assert_eq!(*temporary, (1, false));
    let probe = Alternating { count: Cell::new(0), keys: [&data, &other] };
    assert_eq!(index[&probe], expected);
    assert_eq!(index.get(&probe), Some(temporary));
    assert!(index.contains_key(&probe));
    assert_eq!(index[&probe], *temporary);
    assert_eq!(probe.count.get(), 4);
    let keys: Vec<&[u8]> = index.keys().copied().collect();
    assert_eq!(keys, [&other[..], &data[..]]);
    println!("{:?} {:?} {:?} {}", keys, index[view], temporary, probe.count.get());
}

fn main() {
    for c in 0..=u8::MAX {
        probe([b'/', c, 0, 0xFF], 3);
        probe([c, 0xC0, 0x80, b'.'], 513);
    }
    assert!(Index::<u32>::decoded(1, |_| Decision::Invalid, |_| ()).is_none());
    let empty = Index::<u32>::decoded(1, |_| Decision::Skip, |_| ()).unwrap();
    assert!(empty.is_empty() && empty.get(b"").is_none());
}
