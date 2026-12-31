//! The two causes have identical layouts and text. Only the actual
//! error type is different, including inside a nested boundary.
use bald_error::{Diagnostic, InternalErrorExt, ResultExt, categorize, caused_by, kind};
use bald_error_core::ErrorKind;
use std::fmt;

#[derive(Debug)]
struct First;

#[derive(Debug)]
struct Second;

impl fmt::Display for First {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("bad input")
    }
}
impl fmt::Display for Second {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("bad input")
    }
}
impl std::error::Error for First {}
impl std::error::Error for Second {}

fn main() {
    let first = Diagnostic::invalid_input_cause(First);
    assert_eq!(first.message(), "bad input");
    let first = categorize(ErrorKind::Environment, first.context("section"));
    assert_eq!(kind(&first), ErrorKind::InvalidInput);
    assert!(caused_by::<Diagnostic>(&first));
    assert!(caused_by::<First>(&first));
    assert!(!caused_by::<Second>(&first));
    assert_eq!(format!("{first:#}"), "section: bad input");
    let nested = categorize(ErrorKind::InternalInvariant, Diagnostic::from(first).context("object"));
    assert_eq!(kind(&nested), ErrorKind::InvalidInput);
    assert!(caused_by::<First>(&nested));
    assert!(!caused_by::<Second>(&nested));
    assert_eq!(format!("{nested:#}"), "object: section: bad input");
    let second = categorize(ErrorKind::Environment, Diagnostic::from_cause(ErrorKind::SymbolResolution, Second));
    assert_eq!(kind(&second), ErrorKind::SymbolResolution);
    assert!(!caused_by::<First>(&second));
    assert!(caused_by::<Second>(&second));
    assert_eq!(format!("{second:#}"), "bad input");
    let raw = categorize(ErrorKind::InvalidInput, std::io::Error::other("no output"));
    assert_eq!(kind(&raw), ErrorKind::Environment);
    assert!(caused_by::<std::io::Error>(&raw));
    assert!(!caused_by::<First>(&raw));
    let eager = Err::<u32, _>(First).internal_context("step one").with_kind(ErrorKind::InvalidInput).unwrap_err();
    assert_eq!(kind(&eager), ErrorKind::InternalInvariant);
    assert!(caused_by::<First>(&eager));
    assert_eq!(format!("{eager:#}"), "step one: bad input");
    let mut calls = 0;
    let ok = Ok::<u32, Second>(12).with_internal_context(|| {
        calls += 1;
        "unused"
    });
    assert_eq!(ok.unwrap(), 12);
    assert_eq!(calls, 0);
    let lazy = Err::<u32, _>(Second)
        .with_internal_context(|| {
            calls += 1;
            String::from("step two")
        })
        .with_kind(ErrorKind::InvalidInput)
        .unwrap_err();
    assert_eq!(calls, 1);
    assert_eq!(kind(&lazy), ErrorKind::InternalInvariant);
    assert!(!caused_by::<First>(&lazy));
    assert!(caused_by::<Second>(&lazy));
    assert_eq!(format!("{lazy:#}"), "step two: bad input");
    println!("diagnostics typed=12 chains=6 lazy={calls}");
}
