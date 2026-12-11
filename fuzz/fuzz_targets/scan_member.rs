#![no_main]
use libfuzzer_sys::fuzz_target;
mod common;

fuzz_target!(|data: &[u8]| {
    let data = common::AlignedBytes::new(data);
    let storage = bald_input_storage::LinkStorage::new();
    let _ = bald_test_support_par::par(|par| {
        bald_input_scan::scan_member_retained(par, &storage, "fuzz.o", data.as_slice())
    });
});
