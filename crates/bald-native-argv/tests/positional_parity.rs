#![cfg(unix)]

use bald_native_argv::{HEADER, Parse, positions};
use std::os::unix::ffi::OsStrExt;

const LITERAL: &str = "--bald-internal-literal-file=--bald-internal-native-file=2dff";
const FF: &str = "--bald-internal-native-file=2dff";
const EIGHTY: &str = "--bald-internal-native-file=2d80";
const OPTION: &str = "--no-whole-archive";

fn check_masks(words: [&str; 4], expected: [&[u8]; 4], native_positions: u8) {
    // Keep equal spellings in distinct allocations, as in the original command line.
    let storage = words.map(str::to_owned);
    for mask in 0u8..16 {
        let mut argv = vec![HEADER];
        argv.extend(storage.iter().map(String::as_str));
        let snapshot = argv.clone();
        let mut native = Parse::prepare(&mut argv);
        assert_eq!(argv.len(), 4);
        for (i, position) in positions(&snapshot).enumerate() {
            if mask & (1 << i) != 0 {
                let mut paths = native.positional_paths(std::iter::once(position));
                let path = paths.next().unwrap().unwrap();
                assert_eq!(path.as_os_str().as_bytes(), expected[i], "mask {mask:04b}, position {i}");
                assert!(paths.next().is_none());
            }
        }
        assert_eq!(native.finish().is_ok(), mask & native_positions == native_positions, "mask {mask:04b}");
    }
}

#[test]
fn only_native_positions_must_be_read() {
    // Bit zero is the first word. 1101 skips the native twin, 1010 skips both decoys.
    check_masks([LITERAL, FF, OPTION, EIGHTY], [FF.as_bytes(), b"-\xff", OPTION.as_bytes(), b"-\x80"], 0b1010);
    check_masks([OPTION, EIGHTY, FF, LITERAL], [OPTION.as_bytes(), b"-\x80", b"-\xff", FF.as_bytes()], 0b0110);
}

#[test]
fn repeated_native_arguments_each_need_a_read() {
    check_masks([FF, LITERAL, OPTION, FF], [b"-\xff", FF.as_bytes(), OPTION.as_bytes(), b"-\xff"], 0b1001);
}
