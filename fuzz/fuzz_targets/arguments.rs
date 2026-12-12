#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    let arguments = text.split('\0');
    let _ = bald_test_support_par::par(|par| bald_args::parse(par, arguments));
});
