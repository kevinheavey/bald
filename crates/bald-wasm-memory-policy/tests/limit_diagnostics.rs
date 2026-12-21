use bald_wasm_memory_policy::{LimitError, Maximum, MemoryConfig, PageSize};
use std::num::NonZeroU64;

#[test]
fn rejected_memory_configuration_returns_all_five_reports() {
    let one = NonZeroU64::new(1).unwrap();
    let page = PageSize::Standard;
    let config = MemoryConfig { page, heap: 1, initial: Some(one), maximum: Maximum::Bytes(one) };
    for wide in [false, true] {
        let reports = config.limits(65536, wide, false, false).unwrap_err().diagnostics();
        assert_eq!(
            reports,
            [
                LimitError::HeapAlignment(page),
                LimitError::InitialAlignment(page),
                LimitError::InitialTooSmall(65537),
                LimitError::MaximumAlignment(page),
                LimitError::MaximumTooSmall(65536),
            ]
        );
    }
}

#[test]
fn all_eight_field_reports_take_priority_over_the_format_error() {
    for wide in [false, true] {
        let page = PageSize::Standard;
        let cap = if wide { 1u64 << 34 } else { 1u64 << 32 };
        let config = MemoryConfig {
            page,
            heap: cap + 3,
            initial: NonZeroU64::new(cap + 1),
            maximum: Maximum::Bytes(NonZeroU64::new(cap + 2).unwrap()),
        };
        let reports = config.limits(0, wide, false, false).unwrap_err().diagnostics();
        assert_eq!(
            reports,
            [
                LimitError::HeapAlignment(page),
                LimitError::HeapTooLarge(cap),
                LimitError::InitialAlignment(page),
                LimitError::InitialTooSmall(cap + 3),
                LimitError::InitialTooLarge(cap),
                LimitError::MaximumAlignment(page),
                LimitError::MaximumTooSmall(cap + 65536),
                LimitError::MaximumTooLarge(cap),
            ]
        );
    }
}
