#![cfg(target_os = "linux")]

use super::ctf_suite;

#[test]
fn native_ctf_matches_gnu_without_loading_libctf() {
    ctf_suite::check_native();
}

#[test]
#[ignore = "generates persistent GCC objects and response files for CTF benchmarks"]
fn prepare_native_ctf_benchmark_inputs() {
    ctf_suite::prepare_benchmark();
}
