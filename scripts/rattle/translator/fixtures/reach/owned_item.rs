// Exercise inferred trait method items, including an alias needed for
// deny(unused_imports). All five borrowed types have Rattle reference forms.
#![deny(unused_imports)]
use std::borrow::ToOwned as CopyValue;
use std::ffi::{CStr, CString, OsStr, OsString};
use std::path::{Path, PathBuf};

pub fn program(input: Option<&OsStr>) -> Option<OsString> {
    input.map(CopyValue::to_owned)
}

pub fn path(input: Option<&Path>) -> Option<PathBuf> {
    input.map(std::borrow::ToOwned::to_owned)
}

pub fn text(input: Option<&str>) -> Option<String> {
    input.map(ToOwned::to_owned)
}

pub fn bytes(input: Option<&[u8]>) -> Option<Vec<u8>> {
    input.map(ToOwned::to_owned)
}

pub fn nul(input: Option<&CStr>) -> Option<CString> {
    input.map(CopyValue::to_owned)
}

#[cfg(test)]
fn more(input: Option<&str>) -> Option<String> {
    input.map(ToOwned::to_owned)
}
