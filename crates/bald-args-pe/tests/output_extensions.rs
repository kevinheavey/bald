#![cfg(all(kani, unix))]

use bald_args_pe::coff_output_with_extension;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

#[kani::proof]
#[kani::unwind(10)]
fn coff_side_output_replaces_only_the_last_dot_in_the_last_component() {
    let raw: [u8; 4] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= raw.len());
    let name = &raw[..len];
    let extension = if kani::any() { "lib" } else { "pdb" };
    let path = coff_output_with_extension(Path::new(OsStr::from_bytes(name)), extension);
    let actual = path.as_os_str().as_bytes();

    // Scan forward. Crossing a directory boundary cancels all earlier dots.
    let mut last_dot = None;
    for (index, &byte) in name.iter().enumerate() {
        match byte {
            b'/' => last_dot = None,
            b'.' => last_dot = Some(index),
            _ => {}
        }
    }
    let end = last_dot.unwrap_or(len);
    assert_eq!(actual.len(), end + 4);
    let at: usize = kani::any();
    let expected = if at < end {
        Some(name[at])
    } else if at == end {
        Some(b'.')
    } else {
        extension.as_bytes().get(at - end - 1).copied()
    };
    assert_eq!(actual.get(at).copied(), expected);
    kani::cover!(name == b".\xff" && extension == "lib");
    kani::cover!(name == b"./\xff" && extension == "pdb");
    kani::cover!(name == b"/.x." && extension == "lib");
    kani::cover!(name.is_empty());
}
