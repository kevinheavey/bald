#![cfg(kani)]

use bald_wasm_memory_policy::{Maximum, MemoryConfig, PageSize};
use std::num::NonZeroU64;

#[kani::proof]
#[kani::unwind(8)]
fn rejected_memory_configuration_returns_all_five_reports() {
    let one = NonZeroU64::new(1).unwrap();
    let config = MemoryConfig { page: PageSize::Standard, heap: 1, initial: Some(one), maximum: Maximum::Bytes(one) };
    let reports = config.limits(65536, kani::any(), false, false).unwrap_err().diagnostics();
    assert_eq!(reports.len(), 5);
}
