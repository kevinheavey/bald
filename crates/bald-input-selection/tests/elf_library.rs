#![cfg(all(kani, unix))]

use bald_input_selection::{elf_candidate_path, find_native};
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

#[kani::proof]
#[kani::unwind(12)]
fn rooted_native_exact_library_keeps_each_search_directory() {
    let byte: u8 = kani::any();
    kani::assume(byte >= 0x80);
    let name = [b':', b'/', byte];
    let present: [bool; 2] = kani::any();
    let static_only: bool = kani::any();
    let mut count = 0;
    let actual = find_native([b'a', b'b'], OsStr::from_bytes(&name), static_only, |dir, file| {
        assert_eq!(dir, b'a' + count);
        count += 1;
        let component = [dir];
        let candidate = elf_candidate_path(Path::new(OsStr::from_bytes(&component)), file);
        // Compare path components. The OS treats the separator between the
        // directory and the leading slash of the namespec as one separator.
        let path = candidate.as_os_str().as_bytes();
        assert!(path == [dir, b'/', byte] || path == [dir, b'/', b'/', byte]);
        present[(dir - b'a') as usize].then_some(dir)
    });
    assert_eq!(count, if present[0] { 1 } else { 2 });
    assert_eq!(
        actual,
        if present[0] {
            Some(b'a')
        } else if present[1] {
            Some(b'b')
        } else {
            None
        }
    );
    kani::cover!(!present[0] && actual == Some(b'b') && byte == 0xff);
}
