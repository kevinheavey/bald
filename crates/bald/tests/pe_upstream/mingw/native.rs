//! Cases whose input must be compiled by a MinGW C or C++ frontend.

use crate::support::Fixture;

fn native(name: &str, source: &str, expected: Option<&str>) {
    let Some(t) = Fixture::new() else { return };
    let Some(image) = t.native_exe(name, source) else { return };
    if let Some(expected) = expected {
        t.expect(&image, &[], 0, expected);
    }
}

#[test]
fn t_char16_t() {
    native("t_char16_t", "t_char16_t.c", Some(""));
}

#[test]
fn t_stdint() {
    native("t_stdint", "t_stdint.c", Some(""));
}

#[test]
fn t_intrin() {
    native("t_intrin", "t_intrin.c", None);
}

#[test]
fn t_intrin_cpp() {
    native("t_intrin_cpp", "t_intrin_cpp.cpp", None);
}

#[test]
fn t_iostream() {
    native("t_iostream", "t_iostream.cpp", Some("Hello!\n"));
}

#[test]
fn t_trycatch() {
    native("t_trycatch", "t_trycatch.cpp", Some(""));
}
