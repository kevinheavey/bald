use super::{DynStringOffset, DynamicSymbolHash, HashStyle, dynamic_symbol_hashes};

struct Par;
impl Par {
    fn iter_mut<'a, T>(&self, values: &'a mut [T]) -> std::slice::IterMut<'a, T> {
        values.iter_mut()
    }
}
fn prefetch_read(_: &[u8]) {}

#[derive(Clone, Copy)]
struct Slot(Option<DynamicSymbolHash>);
impl Slot {
    fn write(&mut self, value: DynamicSymbolHash) {
        assert!(self.0.replace(value).is_none());
    }
}
struct Hashes([Slot; 4]);
impl Hashes {
    fn with_capacity(n: usize) -> Self {
        assert!(n == 4);
        Self([Slot(None); 4])
    }
    fn spare_capacity_mut(&mut self) -> &mut [Slot] {
        &mut self.0
    }
    unsafe fn set_len(&mut self, n: usize) {
        assert!(n == 4 && self.0.iter().all(|slot| slot.0.is_some()));
    }
}
struct Bytes([Option<u8>; 9], usize);
impl Bytes {
    fn len(&self) -> usize {
        self.1
    }
    fn reserve(&self, n: usize) {
        assert!(n >= 8);
    }
    fn spare_capacity_mut(&mut self) -> &mut [Option<u8>] {
        &mut self.0[self.1..]
    }
    unsafe fn set_len(&mut self, n: usize) {
        assert!(n == 9 && self.1 == 1);
        self.1 = n;
        let i = kani::any_where(|i: &usize| *i < 9);
        assert!(self.0[i].is_some());
    }
}
fn write_name<'a>(out: &'a mut [Option<u8>], name: &[u8]) -> &'a mut [Option<u8>] {
    for (i, &byte) in name.iter().enumerate() {
        assert!(out[i].replace(byte).is_none());
    }
    assert!(out[name.len()].replace(0).is_none());
    &mut out[name.len() + 1..]
}

#[kani::proof]
#[kani::unwind(6)]
fn two_runs_publish_each_hash_and_byte_once() {
    struct Symbols {
        hashes: Option<Hashes>,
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
    let mut symbols = Symbols { hashes: None, dynstr: Bytes([None; 9], 1) };
    symbols.dynstr.0[0] = Some(0x55);
    let mut offsets = Vec::with_capacity(names.len());
    include!("large.rs");
    let hashes = symbols.hashes.unwrap().0.map(|slot| slot.0.unwrap());
    assert!(symbols.dynstr.len() == 9);
    let mut next = 1;
    assert!(symbols.dynstr.0[0] == Some(0x55));
    for (i, name) in names.iter().enumerate() {
        assert!(offsets[i].index() == next);
        let mut elf = 0_u32;
        let mut gnu = 5381_u32;
        // Two bytes cannot need the high-nibble fold or overflow.
        for &byte in *name {
            elf = elf * 16 + u32::from(byte);
            gnu = gnu * 33 + u32::from(byte);
            assert!(symbols.dynstr.0[next] == Some(byte));
            next += 1;
        }
        assert!(symbols.dynstr.0[next] == Some(0));
        next += 1;
        assert!(hashes[i].elf == elf && hashes[i].gnu == gnu);
    }
    assert!(next == 9);
    kani::cover!(hashes[0] == hashes[3] && hashes[0] != hashes[2]);
}

// Discharge the byte-writer contract used by the checked publication
// model above, including the returned tail and the NUL store.
#[kani::proof]
#[kani::unwind(6)]
fn name_copy_preserves_neighbors() {
    let name: [u8; 2] = kani::any();
    let n = kani::any_where(|n: &usize| *n <= 2);
    let start = kani::any_where(|s: &usize| *s < 5 - n);
    let original: [u8; 5] = kani::any();
    let mut bytes = original.map(std::mem::MaybeUninit::new);
    let tail = super::write_name(&mut bytes[start..], &name[..n]);
    assert_eq!(tail.len(), 5 - start - n - 1);
    // SAFETY: every byte started initialized and the writer only stores bytes.
    let bytes = unsafe { bytes.assume_init_ref() };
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
