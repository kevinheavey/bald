//! A re-placing patch's debug strings: those the image already holds are
//! referred to where they are; only the rest are appended, or the room runs
//! out within a few edits.
use hashbrown::HashMap;

#[inline(always)]
fn find_zero(bytes: &[u8]) -> Option<usize> {
    memchr::memchr(0, bytes)
}

/// The strings a patch may refer to, by their bytes (without the NUL).
/// Every new string goes into the same owned tail.
///
/// ```compile_fail,E0061
/// use bald_wasm_replace_image::strings::Strings;
/// let mut pool = Strings::new(&[], std::iter::empty());
/// pool.place(b"x\0", 0, &mut Vec::new());
/// ```
pub struct Strings<'x> {
    known: HashMap<&'x [u8], u64>,
    tail: Tail,
}

struct Tail {
    start: u64,
    bytes: Vec<u8>,
}

impl<'x> Strings<'x> {
    /// Reuse strings in `ranges` (offset, length) and append after the entire section.
    pub fn new(contents: &'x [u8], ranges: impl Iterator<Item = (u64, u64)>) -> Self {
        let mut known = HashMap::new();
        for (offset, len) in ranges {
            let (Ok(at), Ok(len)) = (usize::try_from(offset), usize::try_from(len)) else {
                continue;
            };
            let Some(range) = contents.get(at..at.saturating_add(len)) else {
                continue;
            };
            let mut start = 0;
            for nul in memchr::memchr_iter(0, range) {
                known.entry(&range[start..nul]).or_insert((at + start) as u64);
                start = nul + 1;
            }
        }
        Strings { known, tail: Tail { start: contents.len() as u64, bytes: Vec::new() } }
    }

    /// The section offset of the NUL-terminated string at `at`, appending it only on a miss.
    pub fn place(&mut self, chunk: &'x [u8], at: usize) -> Option<u64> {
        let (offset, new) = self.tail.locate(chunk, at, |s| self.known.get(s).copied())?;
        if let Some(string) = new {
            self.known.insert(string, offset);
        }
        Some(offset)
    }

    /// Start offset and bytes to append to the section.
    pub fn finish(self) -> (u64, Vec<u8>) {
        (self.tail.start, self.tail.bytes)
    }
}

impl Tail {
    #[inline(always)]
    fn locate<'x>(
        &mut self,
        chunk: &'x [u8],
        at: usize,
        known: impl FnOnce(&[u8]) -> Option<u64>,
    ) -> Option<(u64, Option<&'x [u8]>)> {
        let rest = chunk.get(at..)?;
        let end = find_zero(rest)?;
        let string = &rest[..end];
        if let Some(offset) = known(string) {
            return Some((offset, None));
        }
        let offset = self.start + self.bytes.len() as u64;
        self.bytes.extend_from_slice(string);
        self.bytes.push(0);
        Some((offset, Some(string)))
    }
}

#[cfg(test)]
mod tests {
    use super::Strings;

    #[test]
    fn known_strings_are_referred_to_and_others_appended_once() {
        let contents = b"skip\0main\0rg\0";
        let mut strings = Strings::new(contents, [(5, 8)].into_iter());
        let chunk = b"rg\0new\0main\0new\0";
        assert_eq!(strings.place(chunk, 0), Some(10));
        assert_eq!(strings.place(chunk, 3), Some(13));
        assert_eq!(strings.place(chunk, 7), Some(5));
        assert_eq!(strings.place(chunk, 12), Some(13));
        // "skip" lies outside the ranges given.
        assert_eq!(strings.place(contents, 0), Some(17));
        assert_eq!(strings.place(b"skip\0", 0), Some(17));
        let (start, tail) = strings.finish();
        assert_eq!(start, 13);
        assert_eq!(tail, b"new\0skip\0");
    }

    #[test]
    fn a_fresh_tail_is_reusable_by_the_next_patch() {
        let mut fresh = Strings::new(&[], std::iter::empty());
        assert_eq!(fresh.place(b"a\0", 0), Some(0));
        assert_eq!(fresh.place(b"unterminated", 0), None);
        assert_eq!(fresh.place(b"b\0", 0), Some(2));
        let (start, bytes) = fresh.finish();
        assert_eq!(start, 0);
        assert_eq!(bytes, b"a\0b\0");

        let mut next = Strings::new(&bytes, std::iter::once((start, bytes.len() as u64)));
        assert_eq!(next.place(b"b\0", 0), Some(2));
        assert_eq!(next.place(b"a\0", 0), Some(0));
        assert_eq!(next.place(b"c\0", 0), Some(4));
        let (start, tail) = next.finish();
        assert_eq!(start, 4);
        assert_eq!(tail, b"c\0");
    }
}

#[cfg(kani)]
mod proofs {
    include!("../tests/kani/strings.rs");
}
