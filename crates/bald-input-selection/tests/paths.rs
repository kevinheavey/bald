#![cfg(unix)]

use bald_input_selection::{elf_candidate_path, find_native, wasm};
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

// Expected prefixes come from llvm::sys::path::append in POSIX style.
// Compare bytes because Path equality normalizes repeated separators.
#[test]
fn wasm_names_stay_under_the_search_directory() {
    let shapes = [
        ("", 3, "///"),
        ("d", 0, "d/"),
        ("d", 1, "d/"),
        ("d", 3, "d///"),
        ("d/", 3, "d/"),
        ("/d", 1, "/d/"),
        ("/d/", 3, "/d/"),
    ];
    for (dir, slashes, prefix) in shapes {
        for letter in 'a'..='z' {
            let name = format!("{}{letter}", "/".repeat(slashes));
            let path = wasm::candidate_path(Path::new(dir), &name);
            assert_eq!(path.as_os_str().as_bytes(), format!("{prefix}{letter}").as_bytes(), "{dir:?} {name:?}");
        }
    }
}

// The OS treats the separator between the directory and the leading slash
// of the namespec as one separator.
#[test]
fn rooted_native_names_stay_under_each_search_directory() {
    for byte in 0x80..=0xff {
        for static_only in [false, true] {
            for present in [[false; 2], [false, true], [true, false], [true; 2]] {
                let mut visited = Vec::new();
                let found = find_native(*b"ab", OsStr::from_bytes(&[b':', b'/', byte]), static_only, |dir, file| {
                    let path = elf_candidate_path(Path::new(OsStr::from_bytes(&[dir])), file);
                    assert_eq!(path.as_os_str().as_bytes(), [dir, b'/', b'/', byte]);
                    visited.push(dir);
                    present[usize::from(dir - b'a')].then_some(dir)
                });
                assert_eq!(visited, if present[0] { b"a".as_slice() } else { b"ab" });
                assert_eq!(found, b"ab".iter().copied().zip(present).find_map(|(dir, exists)| exists.then_some(dir)));
            }
        }
    }
}

#[test]
fn native_names_keep_bytes_outside_utf8() {
    let mut names = Vec::new();
    let found: Option<()> = find_native([()], OsStr::from_bytes(b"\xff"), false, |(), file| {
        names.push(file.as_bytes().to_vec());
        None
    });
    assert_eq!(found, None);
    assert_eq!(names, [b"lib\xff.so".as_slice(), b"lib\xff.a"]);
}
