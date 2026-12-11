#![cfg(target_os = "linux")]

use super::ctf_suite;

#[test]
fn native_ctf_preserves_constructed_graphs_and_compilation_unit_associations() {
    ctf_suite::check_graphs();
}
