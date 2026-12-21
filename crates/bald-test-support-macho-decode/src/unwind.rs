//! `__TEXT,__unwind_info`: regular and compressed second-level pages, the
//! common and per-page encodings, personalities and LSDA descriptors.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_macho::image::segments;

const REGULAR: u32 = 2;
const COMPRESSED: u32 = 3;
const PERSONALITY_MASK: u32 = 0x3000_0000;
const HAS_LSDA: u32 = 0x4000_0000;

/// One function's entry. Offsets are from the image's `__TEXT` start.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub function: u32,
    pub encoding: u32,
    /// The personality's GOT slot, by the encoding's 1-based index.
    pub personality: Option<u32>,
    /// The LSDA its descriptor names. libunwind reads it only when the
    /// encoding has `UNWIND_HAS_LSDA`: see [`Entry::has_lsda`].
    pub lsda: Option<u32>,
}

impl Entry {
    /// Whether the unwinder looks for this function's LSDA.
    pub fn has_lsda(&self) -> bool {
        self.encoding & HAS_LSDA != 0
    }
}

/// Every entry in address order, or `None` when the image has no table.
pub fn entries(image: &[u8]) -> Option<Vec<Entry>> {
    let section = (segments(image).into_iter())
        .flat_map(|segment| segment.sections)
        .find(|section| section.segment == "__TEXT" && section.name == "__unwind_info")?;
    let table = &image[section.file_offset as usize..][..section.size as usize];
    let word = |at: usize| Le::get_at::<u32>(table, at);
    assert_eq!(word(0), 1, "__unwind_info version");
    let common: Vec<u32> = (0..word(8) as usize).map(|i| word(word(4) as usize + 4 * i)).collect();
    let personalities: Vec<u32> = (0..word(16) as usize).map(|i| word(word(12) as usize + 4 * i)).collect();
    let (index, index_count) = (word(20) as usize, word(24) as usize);
    let index_entry = |i: usize| (word(index + 12 * i), word(index + 12 * i + 4) as usize, word(index + 12 * i + 8));
    // Descriptors run from the first index entry's offset to the sentinel's.
    let (first, last) = (index_entry(0).2 as usize, index_entry(index_count - 1).2 as usize);
    let lsdas: Vec<(u32, u32)> = (first..last).step_by(8).map(|at| (word(at), word(at + 4))).collect();
    let mut entries = Vec::new();
    for i in 0..index_count - 1 {
        let (base, page, _) = index_entry(i);
        let half = |at: usize| u32::from(Le::get_at::<u16>(table, page + at)) as usize;
        let (start, count) = (page + half(4), half(6));
        match word(page) {
            REGULAR => entries.extend((0..count).map(|e| (word(start + 8 * e), word(start + 8 * e + 4)))),
            COMPRESSED => {
                let local = page + half(8);
                entries.extend((0..count).map(|e| {
                    let packed = word(start + 4 * e);
                    let which = (packed >> 24) as usize;
                    let encoding =
                        common.get(which).copied().unwrap_or_else(|| word(local + 4 * (which - common.len())));
                    (base + (packed & 0x00ff_ffff), encoding)
                }));
            }
            kind => panic!("second-level page kind {kind}"),
        }
    }
    let entries = entries.into_iter().map(|(function, encoding)| {
        let personality = match (encoding & PERSONALITY_MASK) >> 28 {
            0 => None,
            n => Some(personalities[n as usize - 1]),
        };
        let lsda = lsdas.iter().find(|&&(at, _)| at == function).map(|&(_, lsda)| lsda);
        Entry { function, encoding, personality, lsda }
    });
    Some(entries.collect())
}
