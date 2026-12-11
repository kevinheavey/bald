#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| bald_test_support_par::par(|par| bald_pe_pdb::fuzz_decoders(par, data)));
