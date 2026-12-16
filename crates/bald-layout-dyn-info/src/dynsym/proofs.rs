use super::{DynStringOffset, DynamicSymbolHash, HashStyle, dynamic_symbol_hashes};
use std::cell::Cell;
struct Par;
impl Par {
    fn chunks<'a, T>(&self, values: &'a [T], n: usize) -> std::slice::Chunks<'a, T> {
        values.chunks(n)
    }
}
fn prefetch_read(_: &[u8]) {}

struct UninitVec<T>([Cell<Option<T>>; 4]);
impl<T: Copy> UninitVec<T> {
    fn new(n: usize) -> Self {
        assert!(n == 4);
        Self([const { Cell::new(None) }; 4])
    }
    fn writer(&mut self) -> &Self {
        self
    }
    unsafe fn write(&self, i: usize, value: T) {
        assert!(self.0[i].replace(Some(value)).is_none());
    }
    unsafe fn assume_init(self) -> [T; 4] {
        self.0.map(|c| c.into_inner().unwrap())
    }
}
struct Bytes([Cell<Option<u8>>; 9], usize);
impl Bytes {
    fn len(&self) -> usize {
        self.1
    }
    fn reserve(&self, n: usize) {
        assert!(n >= 8);
    }
    unsafe fn set_len(&mut self, n: usize) {
        assert!(n == 9 && self.1 == 1);
        self.1 = n;
        let i = kani::any_where(|i: &usize| *i < 9);
        assert!(self.0[i].get().is_some());
    }
}
fn output_base(bytes: &mut Bytes) -> &Bytes {
    bytes
}
unsafe fn write_name(base: &Bytes, start: DynStringOffset, name: &[u8]) {
    let start = start.index();
    for (i, &byte) in name.iter().enumerate() {
        assert!(base.0[start + i].replace(Some(byte)).is_none());
    }
    assert!(base.0[start + name.len()].replace(Some(0)).is_none());
}

#[kani::proof]
#[kani::unwind(6)]
fn two_runs_publish_each_hash_and_byte_once() {
    struct Symbols {
        hashes: Option<[DynamicSymbolHash; 4]>,
        dynstr: Bytes,
    }
    struct Policy {
        hash_style: HashStyle,
    }
    let policy = Policy { hash_style: HashStyle::Both };
    let par = Par;
    const RUN: usize = 2;
    let a = [kani::any::<u8>()];
    let b = [kani::any::<u8>(), kani::any::<u8>()];
    let names: [&[u8]; 4] = [&a, &[], &b, &a];
    let mut symbols = Symbols { hashes: None, dynstr: Bytes([const { Cell::new(None) }; 9], 1) };
    symbols.dynstr.0[0].set(Some(0x55));
    let mut offsets = Vec::with_capacity(names.len());
    include!("large.rs");
    let hashes = symbols.hashes.unwrap();
    assert!(symbols.dynstr.len() == 9);
    let mut next = 1;
    assert!(symbols.dynstr.0[0].get() == Some(0x55));
    for (i, name) in names.iter().enumerate() {
        assert!(offsets[i].index() == next);
        let mut elf = 0_u32;
        let mut gnu = 5381_u32;
        // Two bytes cannot need the high-nibble fold or overflow.
        for &byte in *name {
            elf = elf * 16 + u32::from(byte);
            gnu = gnu * 33 + u32::from(byte);
            assert!(symbols.dynstr.0[next].get() == Some(byte));
            next += 1;
        }
        assert!(symbols.dynstr.0[next].get() == Some(0));
        next += 1;
        assert!(hashes[i].elf == elf && hashes[i].gnu == gnu);
    }
    assert!(next == 9);
    kani::cover!(hashes[0] == hashes[3] && hashes[0] != hashes[2]);
}

// Discharge the byte-writer contract used by the checked publication
// model above, with the real pointer conversion, copy, and NUL store.
#[kani::proof]
#[kani::unwind(6)]
fn raw_name_copy_preserves_neighbors() {
    let name: [u8; 2] = kani::any();
    let n = kani::any_where(|n: &usize| *n <= 2);
    let start = kani::any_where(|s: &usize| *s < 5 - n);
    let original: [u8; 5] = kani::any();
    let mut bytes = original.to_vec();
    let base = super::output_base(&mut bytes);
    // SAFETY: start + n < 5, and the source is a separate allocation.
    unsafe { super::write_name(base, DynStringOffset::from_usize_unchecked(start), &name[..n]) };
    let i = kani::any_where(|i: &usize| *i < 5);
    if i < start || i > start + n {
        assert!(bytes[i] == original[i]);
    } else if i == start + n {
        assert!(bytes[i] == 0);
    } else {
        assert!(bytes[i] == name[i - start]);
    }
    kani::cover!(n == 0 && start == 4);
    kani::cover!(n == 2 && start == 1);
}
