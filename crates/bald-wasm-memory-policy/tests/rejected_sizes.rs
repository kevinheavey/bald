use bald_wasm_memory_policy::{LimitError, Maximum, MemoryConfig, PageSize};
use std::num::NonZeroU64;

#[test]
fn later_memory_errors_use_the_requested_initial_size() {
    let one = NonZeroU64::new(1).unwrap();
    let config = MemoryConfig { page: PageSize::Standard, heap: 1, initial: Some(one), maximum: Maximum::Bytes(one) };
    assert_eq!(
        config.limits(65536, false, false, false).map_err(|errors| errors.diagnostics()),
        Err(vec![
            LimitError::HeapAlignment(PageSize::Standard),
            LimitError::InitialAlignment(PageSize::Standard),
            LimitError::InitialTooSmall(65537),
            LimitError::MaximumAlignment(PageSize::Standard),
            LimitError::MaximumTooSmall(65536),
        ])
    );
}

#[test]
fn byte_pages_cannot_encode_a_four_gib_memory32_count() {
    let excess = NonZeroU64::new(1u64 << 32).unwrap();
    for (config, expected) in [
        (
            MemoryConfig { page: PageSize::Byte, initial: Some(excess), ..Default::default() },
            LimitError::InitialTooLarge(u64::from(u32::MAX)),
        ),
        (
            MemoryConfig { page: PageSize::Byte, maximum: Maximum::Bytes(excess), ..Default::default() },
            LimitError::MaximumTooLarge(u64::from(u32::MAX)),
        ),
    ] {
        assert_eq!(config.limits(0, false, false, false).map_err(|errors| errors.diagnostics()), Err(vec![expected]));
    }
}
