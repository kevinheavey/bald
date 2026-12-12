#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    bald_fuzz::wasm_input::visit(data, bald_wasm_frontend::fuzz_input);
});
