use bald_wasm_memory_policy::{LimitError, Maximum, MemoryConfig, PageSize};
use std::num::NonZeroU64;

fn check(page: PageSize, wide: bool, base: u64, heap: u64, initial: u64, maximum: u64) {
    let cap = if wide { 1u64 << 34 } else { 1u64 << 32 };
    let unit = if page == PageSize::Standard { 65536 } else { 1 };
    let config = MemoryConfig {
        page,
        heap,
        initial: NonZeroU64::new(initial),
        maximum: NonZeroU64::new(maximum).map_or(Maximum::Automatic, Maximum::Bytes),
    };
    let result = config.limits(base, wide, false, false);

    // The maximum is checked against the page-rounded winning initial request,
    // even when an earlier check has already rejected that request.
    let required = base + heap;
    let requested_bytes = if initial == 0 { required } else { initial };
    let rounded = (requested_bytes + unit - 1) & !(unit - 1);
    let expected = [
        (!heap.is_multiple_of(unit)).then_some(LimitError::HeapAlignment(page)),
        (required > cap).then_some(LimitError::HeapTooLarge(cap - base)),
        (!initial.is_multiple_of(unit)).then_some(LimitError::InitialAlignment(page)),
        (initial != 0 && initial < required).then_some(LimitError::InitialTooSmall(required)),
        (initial > cap).then_some(LimitError::InitialTooLarge(cap)),
        (!maximum.is_multiple_of(unit)).then_some(LimitError::MaximumAlignment(page)),
        (maximum != 0 && maximum < rounded).then_some(LimitError::MaximumTooSmall(rounded)),
        (maximum > cap).then_some(LimitError::MaximumTooLarge(cap)),
    ];
    let mut expected: Vec<_> = expected.into_iter().flatten().collect();
    if expected.is_empty() && !wide && unit == 1 && rounded > u64::from(u32::MAX) {
        expected.push(LimitError::InitialTooLarge(u64::from(u32::MAX)));
    }
    assert_eq!(
        result.err().map(|errors| errors.diagnostics()).unwrap_or_default(),
        expected,
        "{config:?}, base {base}, wide {wide}"
    );
}

#[test]
fn memory_diagnostics_at_page_and_address_boundaries() {
    for wide in [false, true] {
        let cap = if wide { 1u64 << 34 } else { 1u64 << 32 };
        let counts = [0, 1, 65535, 65536, 65537, cap - 65536, cap + 1];
        for page in [PageSize::Byte, PageSize::Standard] {
            for base in [1, 4, 255, 65535, 65536] {
                for heap in counts {
                    for initial in counts {
                        for maximum in counts {
                            check(page, wide, base, heap, initial, maximum);
                        }
                    }
                }
            }
        }
    }
}
