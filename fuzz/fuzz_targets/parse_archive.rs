#![no_main]
use libfuzzer_sys::fuzz_target;
mod common;

fuzz_target!(|data: &[u8]| {
    if data.is_empty() {
        return;
    }
    let thin = data[0] & 1 != 0;
    let data = common::AlignedBytes::new(&data[1..]);
    let storage = bald_input_storage::LinkStorage::new();
    let context = bald_input_load::InputContext::new(&storage, Default::default(), false, false, None);
    let _ = bald_test_support_par::par(|par| {
        if thin {
            bald_input_archive::parse_archive::<true>(par, &context, "fuzz.a", data.as_slice())
        } else {
            bald_input_archive::parse_archive::<false>(par, &context, "fuzz.a", data.as_slice())
        }
    });
});
