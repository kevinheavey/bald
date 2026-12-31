// Keep the two ordinary functions separate so both overrides are checked
// at a real borrow boundary, inside and outside the defining module.
use core::ops::Deref as View;
use std::ffi::{OsStr, OsString};
use std::path::{Path as Borrowed, PathBuf};

pub struct FileName(pub PathBuf);

impl View for FileName {
    type Target = Borrowed;

    #[inline]
    fn deref(&self) -> &std::path::Path {
        &self.0
    }
}

pub struct Word(pub OsString);

impl core::ops::Deref for Word {
    type Target = std::ffi::OsStr;

    fn deref(&self) -> &Self::Target {
        self.0.as_os_str()
    }
}

pub fn path(file: &FileName) -> &Borrowed {
    file
}

pub fn word(text: &Word) -> &OsStr {
    text
}

#[cfg(test)]
mod client {
    use super::{FileName, Word, path, word};
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;
    use std::path::PathBuf;

    #[test]
    fn borrowed_bytes() {
        for n in 0..=255u8 {
            let raw = [n, b'/', 0xff, 0, 3];
            let file = FileName(PathBuf::from(OsString::from_vec(raw.to_vec())));
            let text = Word(OsString::from_vec(raw.to_vec()));
            let a = path(&file).as_os_str().as_encoded_bytes();
            let b = word(&text).as_encoded_bytes();
            assert_eq!(a, &raw[..]);
            assert_eq!(b, &raw[..]);
            assert_eq!(a.as_ptr(), file.0.as_os_str().as_encoded_bytes().as_ptr());
            assert_eq!(b.as_ptr(), text.0.as_os_str().as_encoded_bytes().as_ptr());
            assert_eq!(file.as_os_str().as_encoded_bytes(), a);
            assert_eq!(text.as_encoded_bytes(), b);
        }
    }
}
