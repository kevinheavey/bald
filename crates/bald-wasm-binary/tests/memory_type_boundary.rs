use bald_wasm_binary::binary::memory_type;
use bald_wasm_memory_policy::{Maximum, MemoryConfig, PageSize};

#[test]
#[cfg_attr(kani, kani::proof)]
#[cfg_attr(kani, kani::unwind(25))]
fn memory_type_longest_descriptor() {
    let config = MemoryConfig { page: PageSize::Byte, maximum: Maximum::Fixed, ..Default::default() };
    let limits = config.limits(u64::MAX, true, true, false).unwrap();
    let mut bytes = Vec::new();
    memory_type(&mut bytes, limits);
    assert_eq!(bytes.len(), 22);
    assert_eq!(bytes[0], 15);
    for start in [1, 11] {
        assert_eq!(&bytes[start..start + 9], &[0xff; 9]);
        assert_eq!(bytes[start + 9], 1);
    }
    assert_eq!(bytes[21], 0);
}
