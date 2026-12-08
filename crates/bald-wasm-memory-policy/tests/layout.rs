#![cfg(kani)]

use bald_wasm_memory_policy::{Maximum, MemoryConfig, PageSize};
use std::num::NonZeroU64;

// Work in u128 bytes so computing the required size, rounding up and converting
// even a full 64-bit address space to bytes cannot wrap in the oracle.
fn check(page: PageSize, wide: bool, bytes_per_page: u128, cli_pages: u128, format_pages: u128) {
    let (base, heap, requested_initial, requested_max): (u64, u64, u64, u64) = kani::any();
    let (fixed, shared, pic): (bool, bool, bool) = kani::any();
    let maximum =
        if fixed { Maximum::Fixed } else { NonZeroU64::new(requested_max).map_or(Maximum::Automatic, Maximum::Bytes) };
    let config = MemoryConfig { page, heap, initial: NonZeroU64::new(requested_initial), maximum };
    let result = config.limits(base, wide, shared, pic);

    let cli_bytes = cli_pages * bytes_per_page;
    let needed = u128::from(base) + u128::from(heap);
    let initial = u128::from(requested_initial);
    let initial_pages = if initial == 0 { needed.div_ceil(bytes_per_page) } else { initial / bytes_per_page };
    let max = u128::from(requested_max);
    let explicit = !fixed && max != 0;
    let max_pages = if explicit {
        Some(max / bytes_per_page)
    } else if (fixed && initial_pages != 0) || (shared && !pic) {
        Some(initial_pages)
    } else if shared {
        Some(cli_pages)
    } else {
        None
    };

    let fits = u128::from(heap).is_multiple_of(bytes_per_page)
        && (heap == 0 || needed <= cli_bytes)
        && (initial == 0 || initial.is_multiple_of(bytes_per_page) && initial >= needed && initial <= cli_bytes)
        && initial_pages <= format_pages
        && (!explicit || max.is_multiple_of(bytes_per_page) && max <= cli_bytes)
        && max_pages.is_none_or(|n| n >= initial_pages);
    assert_eq!(result.is_ok(), fits);
    if let Ok(memory) = result {
        assert_eq!(u128::from(memory.initial()), initial_pages);
        assert_eq!(memory.maximum().map(u128::from), max_pages);
        assert_eq!((memory.page(), memory.shared(), memory.memory64()), (page, shared, wide));
        kani::cover!(
            fixed && !shared && initial_pages == 0 && max_pages.is_none(),
            "a fixed zero-page image stays growable"
        );
        kani::cover!(
            shared && pic && initial_pages < cli_pages && max_pages == Some(cli_pages),
            "shared PIC memory can grow to its cap"
        );
    }
}

#[kani::proof]
fn memory32_standard_limits() {
    check(PageSize::Standard, false, 65536, 65536, 65536);
}
#[kani::proof]
fn memory32_byte_limits() {
    check(PageSize::Byte, false, 1, (1 << 32) - 1, (1 << 32) - 1);
}
#[kani::proof]
fn memory64_standard_limits() {
    check(PageSize::Standard, true, 65536, 1 << 18, 1 << 48);
}
#[kani::proof]
fn memory64_byte_limits() {
    check(PageSize::Byte, true, 1, 1 << 34, (1 << 64) - 1);
}
