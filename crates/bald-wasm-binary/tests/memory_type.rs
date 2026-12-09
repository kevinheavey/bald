#![cfg(kani)]

use bald_binary_write::write_uleb128;
use bald_wasm_binary::binary::memory_type;
use bald_wasm_memory_policy::{Maximum, MemoryConfig, PageSize};
use std::num::NonZeroU64;

#[kani::proof]
#[kani::unwind(6)]
fn memory_type_unsigned_field() {
    let value: u64 = kani::any();
    let mut bytes = Vec::with_capacity(11);
    bytes.push(0x5a);
    write_uleb128(&mut bytes, value);
    let length = (u64::BITS - value.leading_zeros()).max(1).div_ceil(7) as usize;
    assert_eq!(bytes.len(), 1 + length);
    assert_eq!(bytes[0], 0x5a);
    // An arbitrary position witnesses the payload and continuation rules
    // throughout the appended field, including the last byte of a full u64.
    let i: usize = kani::any_where(|i| *i < length);
    let b = bytes[1 + i];
    assert_eq!(u64::from(b & 0x7f), (value >> (7 * i)) & 0x7f);
    assert_eq!(b >= 0x80, i + 1 < length);
    kani::cover!(length == 10 && i == 9, "last byte of a ten-byte field");
}

// Record each call to the unsigned writer in a fixed-width slot. The
// independent harness above checks the real implementation of that primitive.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn record_field(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[kani::proof]
#[kani::stub(write_uleb128, record_field)]
#[kani::unwind(10)]
fn memory_type_field_order() {
    let (custom, wide, shared, pic, fixed): (bool, bool, bool, bool, bool) = kani::any();
    let page = if custom { PageSize::Byte } else { PageSize::Standard };
    let maximum =
        if fixed { Maximum::Fixed } else { NonZeroU64::new(kani::any()).map_or(Maximum::Automatic, Maximum::Bytes) };
    let config = MemoryConfig { page, maximum, ..Default::default() };
    if let Ok(memory) = config.limits(kani::any(), wide, shared, pic) {
        let mut bytes = Vec::with_capacity(32);
        memory_type(&mut bytes, memory);
        let flags =
            u64::from(memory.maximum().is_some()) + 2 * u64::from(shared) + 4 * u64::from(wide) + 8 * u64::from(custom);
        let mut words = bytes.chunks_exact(8);
        assert!(words.remainder().is_empty());
        let mut next = || words.next().map(|word| u64::from_le_bytes(word.try_into().unwrap()));
        assert_eq!(next(), Some(flags));
        assert_eq!(next(), Some(memory.initial()));
        if let Some(max) = memory.maximum() {
            assert_eq!(next(), Some(max));
        }
        if custom {
            assert_eq!(next(), Some(0));
        }
        assert_eq!(next(), None);
        kani::cover!(memory.maximum() == Some(u64::MAX) && memory.initial() == u64::MAX, "two full-width page counts");
    }
}
