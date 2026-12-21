//! Decode actual memory descriptors at page, continuation and integer boundaries.
use bald_binary_write::write_uleb128;
use bald_wasm_binary::binary::{Reader, memory_type};
use bald_wasm_memory_policy::{Maximum, MemoryConfig, PageSize};
use std::num::NonZeroU64;

#[test]
fn unsigned_fields_are_canonical_at_each_width_change() {
    let mut values = vec![0, 1, u64::MAX];
    for i in (7..64).step_by(7) {
        let pivot = 1_u64 << i;
        values.extend([pivot - 1, pivot, pivot + 1]);
    }
    let mut bytes = vec![90];
    for &value in &values {
        write_uleb128(&mut bytes, value);
    }
    let mut reader = Reader::new(&bytes);
    assert_eq!(reader.byte().unwrap(), 90);
    for value in values {
        let start = reader.pos;
        assert_eq!(reader.u64().unwrap(), value);
        let width = u64::BITS - value.leading_zeros();
        assert_eq!(reader.pos - start, width.max(1).div_ceil(7) as usize);
        let (last, rest) = bytes[start..reader.pos].split_last().unwrap();
        assert!(*last < 128 && (*last != 0 || rest.is_empty()));
        assert!(rest.iter().all(|&byte| byte >= 128));
    }
    reader.finish().unwrap();
}

#[test]
fn validated_memory_fields_include_optional_maximum_and_exponent() {
    for page in [PageSize::Byte, PageSize::Standard] {
        for wide in [false, true] {
            for shared in [false, true] {
                for pic in [false, true] {
                    for maximum in
                        [Maximum::Automatic, Maximum::Fixed, Maximum::Bytes(NonZeroU64::new(1 << 26).unwrap())]
                    {
                        let config = MemoryConfig { page, maximum, ..Default::default() };
                        for base in [0, 1, 127, 128, 1 << 20, u64::MAX] {
                            let Ok(memory) = config.limits(base, wide, shared, pic) else { continue };
                            let mut bytes = vec![90];
                            memory_type(&mut bytes, memory);
                            let mut r = Reader::new(&bytes);
                            assert_eq!(r.byte().unwrap(), 90);
                            let flags = u32::from(memory.maximum().is_some())
                                + 2 * u32::from(shared)
                                + 4 * u32::from(wide)
                                + 8 * u32::from(page == PageSize::Byte);
                            assert_eq!(r.u32().unwrap(), flags);
                            assert_eq!(r.u64().unwrap(), memory.initial());
                            if let Some(limit) = memory.maximum() {
                                assert_eq!(r.u64().unwrap(), limit);
                            }
                            if page == PageSize::Byte {
                                assert_eq!(r.u32().unwrap(), 0);
                            }
                            r.finish().unwrap();
                        }
                    }
                }
            }
        }
    }
}
