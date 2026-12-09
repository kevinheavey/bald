#![cfg(all(kani, unix))]

use bald_native_argv::{HEADER, Parse};
use std::os::unix::ffi::OsStrExt;

#[kani::proof]
#[kani::unwind(35)]
fn short_joined_output_retains_the_suffix_selected_by_the_driver() {
    if kani::any() { check::<true>() } else { check::<false>() }
}

fn check<const WHOLE: bool>() {
    let word = "-ox=--bald-internal-native-file=ff";
    let mut argv = vec![HEADER, word];
    let mut native = Parse::prepare(&mut argv);
    assert!(native.finish().is_err(), "the native suffix is registered before dispatch");
    let text = if WHOLE { argv[0] } else { &argv[0][2..] };
    let path = native.output(text).unwrap();
    assert_eq!(path.as_os_str().as_bytes(), if WHOLE { b"-ox=\xff".as_slice() } else { b"x=\xff" });
    assert!(native.finish().is_ok());
    kani::cover!(true);
}
