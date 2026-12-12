//! A re-placing patch's debug strings: those the image already holds are
//! referred to where they are; only the rest are appended, or the room runs
//! out within a few edits.
use hashbrown::HashMap;

#[inline(always)]
fn find_zero(bytes: &[u8]) -> Option<usize> {
    memchr::memchr(0, bytes)
}

/// The strings a patch may refer to, by their bytes (without the NUL).
pub struct Strings<'x> {
    known: HashMap<&'x [u8], u64>,
    /// Where the strings this patch appends start, and their total length.
    appended: (u64, u64),
}

impl<'x> Strings<'x> {
    /// The strings in `ranges` (offset, length) of a string section whose
    /// contents are `contents`, which ends where a patch appends at `end`.
    pub fn new(contents: &'x [u8], ranges: impl Iterator<Item = (u64, u64)>, end: u64) -> Self {
        let mut known = HashMap::new();
        for (offset, len) in ranges {
            let (Ok(at), Ok(len)) = (usize::try_from(offset), usize::try_from(len)) else { continue };
            let Some(range) = contents.get(at..at.saturating_add(len)) else { continue };
            let mut start = 0;
            for nul in memchr::memchr_iter(0, range) {
                known.entry(&range[start..nul]).or_insert((at + start) as u64);
                start = nul + 1;
            }
        }
        Strings { known, appended: (end, 0) }
    }

    #[inline]
    pub fn appended(&self) -> (u64, u64) {
        self.appended
    }

    /// The offset of the string at `at` in `chunk` (up to its NUL), one the
    /// image holds or else appended to `tail`.
    pub fn place(&mut self, chunk: &'x [u8], at: usize, tail: &mut Vec<u8>) -> Option<u64> {
        let (offset, new) = locate(chunk, at, tail, &mut self.appended, |s| self.known.get(s).copied())?;
        if let Some(string) = new {
            self.known.insert(string, offset);
        }
        Some(offset)
    }
}

#[inline(always)]
fn locate<'x>(
    chunk: &'x [u8],
    at: usize,
    tail: &mut Vec<u8>,
    appended: &mut (u64, u64),
    known: impl FnOnce(&[u8]) -> Option<u64>,
) -> Option<(u64, Option<&'x [u8]>)> {
    let rest = chunk.get(at..)?;
    let string = &rest[..find_zero(rest)?];
    if let Some(offset) = known(string) {
        return Some((offset, None));
    }
    let offset = appended.0 + appended.1;
    tail.extend_from_slice(string);
    tail.push(0);
    appended.1 += string.len() as u64 + 1;
    Some((offset, Some(string)))
}

#[cfg(test)]
mod tests {
    use super::Strings;

    #[test]
    fn known_strings_are_referred_to_and_others_appended_once() {
        let contents = b"skip\0main\0rg\0";
        let mut strings = Strings::new(contents, [(5u64, 8u64)].into_iter(), 13);
        let chunk = b"rg\0new\0main\0new\0";
        let mut tail = Vec::new();
        assert_eq!(strings.place(chunk, 0, &mut tail), Some(10));
        assert_eq!(strings.place(chunk, 3, &mut tail), Some(13));
        assert_eq!(strings.place(chunk, 7, &mut tail), Some(5));
        assert_eq!(strings.place(chunk, 12, &mut tail), Some(13));
        assert_eq!(tail, b"new\0");
        assert_eq!(strings.appended(), (13, 4));
        // "skip" lies outside the ranges given.
        assert_eq!(strings.place(contents, 0, &mut tail), Some(17));
        assert_eq!(strings.appended(), (13, 9));
        assert_eq!(strings.place(b"skip\0", 0, &mut tail), Some(17));
        assert_eq!(strings.appended(), (13, 9));
    }
}

#[cfg(kani)]
mod proofs {
    include!("../tests/kani/strings.rs");
}
