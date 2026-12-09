use super::{LimitError, Maximum, MemoryConfig, PageSize};
use std::num::NonZeroU64;

fn check(page: PageSize, wide: bool) {
    // Each request can sit at either end of a page or at the architecture's CLI cap.
    fn request(cap: u64) -> u64 {
        match kani::any::<u8>() % 7 {
            0 => 0,
            1 => 1,
            2 => 65535,
            3 => 65536,
            4 => 65537,
            5 => cap - 65536,
            _ => cap + 1,
        }
    }
    let cap = if wide { 1u64 << 34 } else { 1u64 << 32 };
    let unit = if page == PageSize::Standard { 65536 } else { 1 };
    let base = u64::from(kani::any::<u16>()) + 1;
    let heap = request(cap);
    let initial = request(cap);
    let maximum = request(cap);
    let config = MemoryConfig {
        page,
        heap,
        initial: NonZeroU64::new(initial),
        maximum: NonZeroU64::new(maximum).map_or(Maximum::Automatic, Maximum::Bytes),
    };
    let which = usize::from(kani::any::<u8>());
    let mut reports = 0;
    let mut selected = None;
    let format = config.check_limits(base, wide, false, false, |error| {
        if reports == which {
            selected = Some(error);
        }
        reports += 1;
        Ok(())
    });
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
    let mut count = 0;
    let mut message = None;
    for event in expected {
        if let Some(error) = event {
            if count == which {
                message = Some(error);
            }
            count += 1;
        }
    }
    // One-byte memory32 pages need a representable page count even when all
    // command-line limits fit the nominal 4 GiB address space.
    assert_eq!(reports, count);
    assert_eq!(selected, message);
    if count == 0 {
        if !wide && unit == 1 && rounded > u64::from(u32::MAX) {
            assert_eq!(format, Err(LimitError::InitialTooLarge(u64::from(u32::MAX))));
        } else {
            assert!(format.is_ok());
        }
    }
    kani::cover!(reports >= if page == PageSize::Byte { 2 } else { 5 });
    kani::cover!(reports == 0 && heap > 0 && maximum > 0);
}

#[kani::proof]
#[kani::unwind(12)]
fn wasm32_byte_memory_reports() {
    check(PageSize::Byte, false);
}

#[kani::proof]
#[kani::unwind(12)]
fn wasm32_standard_memory_reports() {
    check(PageSize::Standard, false);
}

#[kani::proof]
#[kani::unwind(12)]
fn wasm64_byte_memory_reports() {
    check(PageSize::Byte, true);
}

#[kani::proof]
#[kani::unwind(12)]
fn wasm64_standard_memory_reports() {
    check(PageSize::Standard, true);
}
