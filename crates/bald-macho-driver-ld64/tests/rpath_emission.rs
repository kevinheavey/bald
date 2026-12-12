#![cfg(kani)]

use bald_args_diagnostics::Diagnostics;
use bald_args_macho::MachoArgs;
use std::borrow::Cow;
use std::mem::ManuallyDrop;

pub fn decode_fixture(name: &str) -> Cow<'_, [u8]> {
    let byte = match name.as_bytes() {
        [0, b'8', b'0'] => 0x80,
        [0, b'b', b'f'] => 0xbf,
        _ => panic!("unexpected runtime path"),
    };
    Cow::Owned(vec![byte])
}

pub fn unexpected_error_drop(_: &mut anyhow::Error) {
    panic!("small valid paths cannot construct an error")
}

pub fn unexpected_warning(_: &Diagnostics, _: std::fmt::Arguments<'_>) {
    panic!("duplicate warnings were disabled")
}

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected command-size diagnostic")
}

#[kani::proof]
#[kani::stub(Diagnostics::warn, unexpected_warning)]
#[kani::stub(bald_input_file_name::decode, decode_fixture)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::unwind(8)]
fn rpath_deduplication_preserves_first_occurrences_of_distinct_native_paths() {
    // Both bytes would turn into the same Unicode replacement character.
    let picks = [kani::any::<bool>(), kani::any::<bool>(), kani::any::<bool>()];
    let name = |a| String::from(if a { "\x0080" } else { "\x00bf" });
    let names = [name(picks[0]), name(picks[1]), name(picks[2])];
    let mut options = ManuallyDrop::new(MachoArgs::default());
    options.no_warn_duplicate_rpath = true;
    let paths = bald_macho_driver_ld64::rpaths(&Diagnostics::default(), &options, &names);
    let both = picks[1] != picks[0] || picks[2] != picks[0];
    let count = if both { 2 } else { 1 };
    assert_eq!(paths.len(), count);
    let first: &[u8] = paths[0].as_ref();
    assert!(first == [if picks[0] { 0x80 } else { 0xbf }]);
    if both {
        let second: &[u8] = paths[1].as_ref();
        assert!(second == [if picks[0] { 0xbf } else { 0x80 }]);
    }
    let reserved = bald_macho_core::rpaths_size(&paths).unwrap_or_else(|error| {
        std::mem::forget(error);
        panic!("a pair of one-byte runtime paths fits in the command table");
    });
    assert_eq!(reserved as usize, count * 16);
    kani::cover!(picks == [true, false, true]);
    kani::cover!(picks == [false; 3]);
}
