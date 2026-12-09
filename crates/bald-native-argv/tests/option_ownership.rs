#![cfg(all(kani, unix))]

use bald_native_argv::transport;
use std::ffi::OsString;
use std::os::unix::ffi::{OsStrExt, OsStringExt};

// None of the three UTF-8 words begins with a reserved internal marker.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn plain_spelling(_: &str) -> bool {
    false
}

// Transport examines only the leading control words after appending this
// final native argument. Its encoded payload is opaque to the word-count rule.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn encoded_final_word(_: &str, bytes: &[u8]) -> String {
    assert!(bytes == b"i\xff");
    String::from("encoded")
}

// In this corpus all option words are ASCII and the two-byte input is
// invalid UTF-8. The native executable check uses the real OS conversion.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn decode_word(word: OsString) -> Result<String, OsString> {
    match word.as_bytes() {
        b"-o" => Ok("-o".into()),
        b"-rpath" => Ok("-rpath".into()),
        b"result" => Ok("result".into()),
        b"i\xff" => Err(word),
        _ => panic!("word outside the ownership fixture"),
    }
}

#[kani::proof]
#[kani::stub(std::ffi::OsString::into_string, decode_word)]
#[kani::stub(bald_native_argv::needs_escape, plain_spelling)]
#[kani::stub(bald_native_argv::encode, encoded_final_word)]
#[kani::unwind(8)]
fn native_transport_preserves_output_operand_boundaries() {
    // Both names have the same length. Only the name of the output changes.
    if kani::any() {
        check_output::<true>();
    } else {
        check_output::<false>();
    }
}

fn check_output<const OPTION_NAME: bool>() {
    let name = if OPTION_NAME { "-rpath" } else { "result" };
    let input = OsString::from_vec(vec![b'i', 0xff]);
    let words = transport(vec!["-o".into(), name.into(), input]).unwrap();
    assert!(words.len() == 4, "output operand and native input must remain distinct");
    assert!(words[1] == "-o" && words[2] == name && words[3] == "encoded", "operand order changed");
}
