//! The characteristics that an object's sections give each output section.
use bald_cache_codec::Cursor;
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_CNT_UNINITIALIZED_DATA};
use rustc_hash::FxHashMap;

// The same input bits which section discovery contributes to the image.
const OUTPUT_FLAGS: u32 =
    0xFF00_0000 | IMAGE_SCN_CNT_CODE | IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_CNT_UNINITIALIZED_DATA;

/// Most objects contribute to at most four output sections. Keep those
/// summaries inline so decoding a large replacement state adds no allocations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SectionFlags {
    Inline { words: [u64; 4], len: u8 },
    Heap(Vec<u64>),
}
impl Default for SectionFlags {
    fn default() -> Self {
        Self::Inline { words: [0; 4], len: 0 }
    }
}
impl SectionFlags {
    pub fn as_slice(&self) -> &[u64] {
        match self {
            Self::Inline { words, len } => &words[..usize::from(*len)],
            Self::Heap(words) => words,
        }
    }
    fn as_mut_slice(&mut self) -> &mut [u64] {
        match self {
            Self::Inline { words, len } => &mut words[..usize::from(*len)],
            Self::Heap(words) => words,
        }
    }
    fn include(&mut self, word: u64) {
        if let Some(old) = self.as_mut_slice().iter_mut().find(|old| **old >> 32 == word >> 32) {
            *old |= word;
            return;
        }
        match self {
            Self::Inline { words, len } if usize::from(*len) < words.len() => {
                words[usize::from(*len)] = word;
                *len += 1;
            }
            Self::Inline { words, .. } => {
                let mut heap = Vec::with_capacity(8);
                heap.extend_from_slice(words);
                heap.push(word);
                *self = Self::Heap(heap);
            }
            Self::Heap(words) => words.push(word),
        }
    }
}

/// Coalesce flags by stable output index, ignoring section count and geometry.
pub fn section_flags(sections: impl Iterator<Item = (u32, u32)>) -> SectionFlags {
    let mut flags = SectionFlags::default();
    // Where each output's word is, once there are many.
    let mut places: FxHashMap<u32, usize> = FxHashMap::default();
    for (out, chars) in sections {
        let word = (u64::from(out) << 32) | u64::from(chars & OUTPUT_FLAGS);
        let SectionFlags::Heap(words) = &mut flags else {
            flags.include(word);
            continue;
        };
        if words.len() < 32 {
            flags.include(word);
            continue;
        }
        if places.is_empty() {
            places.extend(words.iter().enumerate().map(|(at, word)| ((word >> 32) as u32, at)));
        }
        let at = *places.entry(out).or_insert(words.len());
        match words.get_mut(at) {
            Some(old) => *old |= word,
            None => words.push(word),
        }
    }
    flags.as_mut_slice().sort_unstable();
    flags
}

pub fn write_flags(bytes: &mut Vec<u8>, flags: &SectionFlags) {
    let flags = flags.as_slice();
    bald_cache_codec::write_usize(bytes, flags.len());
    for word in flags {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
}
pub fn read_flags(cursor: &mut Cursor<'_>) -> Option<SectionFlags> {
    let len = cursor.count::<8>()?;
    if len <= 4 {
        let mut words = [0; 4];
        for word in &mut words[..len] {
            *word = u64::from_le_bytes(cursor.array::<8>()?);
        }
        Some(SectionFlags::Inline { words, len: len as u8 })
    } else {
        let words = (0..len).map(|_| Some(u64::from_le_bytes(cursor.array::<8>()?))).collect::<Option<_>>()?;
        Some(SectionFlags::Heap(words))
    }
}

/// Total input flags are needed only after an object's summary changes.
pub fn combined_flags<'a>(summaries: impl Iterator<Item = &'a [u64]>) -> SectionFlags {
    section_flags(summaries.flatten().map(|&word| ((word >> 32) as u32, word as u32)))
}

/// Required flags may be added only when the image already supplies them.
/// Losing flags while other input contributions remain changes their policy.
/// An output with no remaining inputs can keep its retired storage, just as
/// re-placing patches retain unused code and their enclosing output sections.
pub fn flags_preserved(before: &[u64], after: &[u64], output: impl Fn(u32) -> Option<u32>) -> bool {
    let mut previous = before.iter().copied().peekable();
    for &word in after {
        let out = (word >> 32) as u32;
        while previous.peek().is_some_and(|&old| old >> 32 < u64::from(out)) {
            previous.next();
        }
        let now = word as u32;
        let lost = previous.peek().is_some_and(|&old| old >> 32 == u64::from(out) && old as u32 & !now != 0);
        if lost || output(out).is_none_or(|chars| now & !chars != 0) {
            return false;
        }
    }
    true
}

#[test]
fn flags_of_many_outputs_are_joined() {
    // Each output appears three times, with a bit of its own each time.
    let bits = [0x20, 0x40, 0x4000_0000];
    let sections = (0..300_u32).map(|at| (at * 7 % 100, bits[at as usize / 100]));
    let expected: Vec<_> = (0..100_u64).map(|out| (out << 32) | 0x4000_0060).collect();
    assert_eq!(section_flags(sections).as_slice(), expected);
}
