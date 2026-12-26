//! A sparse output kept and put back never writes through Cargo's hard link.
#![cfg(target_os = "linux")]

use std::fs::File;
use std::os::unix::fs::FileExt as _;

#[test]
fn sparse_restorations_and_edits_preserve_the_cargo_peer() {
    let directory = tempfile::tempdir().unwrap();
    let output = directory.path().join("output");
    let cache = directory.path().join("cache");
    let peer = directory.path().join("cargo-peer");
    let file = File::create(&output).unwrap();
    file.set_len(20 << 20).unwrap();
    file.write_all_at(b"previous", 123).unwrap();
    std::fs::hard_link(&output, &peer).unwrap();
    for body in [b"previous".as_slice(), b"current!"] {
        let expected = bald_input_name::metadata_identity(&std::fs::metadata(&output).unwrap());
        bald_test_support_par::par(|par| bald_output_retain::retain(par, &output, &cache));
        std::fs::remove_file(&output).unwrap();
        assert!(bald_test_support_par::par(|par| bald_output_retain::restore(par, None, &output, &cache, expected)));
        let mut bytes = [0; 8];
        File::open(&output).unwrap().read_exact_at(&mut bytes, 123).unwrap();
        assert_eq!(&bytes, body);
        File::open(&peer).unwrap().read_exact_at(&mut bytes, 123).unwrap();
        assert_eq!(&bytes, b"previous");
        File::options().write(true).open(&output).unwrap().write_all_at(b"current!", 123).unwrap();
    }
}
