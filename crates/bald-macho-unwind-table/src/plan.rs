//! Which entries share a page, and which encodings a page can name.

use crate::write::Page;
use crate::{COMMON_ENCODINGS, PAGE_ENTRIES, UnwindEntry, folds};
use bald_macho_types::{UNWIND_ARM64_MODE_DWARF, UNWIND_MODE_MASK, UNWIND_X86_64_MODE_DWARF};

/// A second-level page's capacity in 32-bit words, less the compressed
/// header: kind, then four 16-bit fields.
const PAGE_WORDS: usize = 0x1000 / 4 - 3;
/// Encoding indexes are 8 bits: common ones first, then a page's own.
pub(crate) const ENCODINGS: usize = 256;
/// An entry's offset from its page's first function is 24 bits.
pub(crate) const OFFSET_MASK: u32 = 0x00ff_ffff;

/// The first entry of each run that folds.
pub(crate) fn fold(entries: &[UnwindEntry], x86: bool) -> Vec<UnwindEntry> {
    let mut folded: Vec<UnwindEntry> = Vec::with_capacity(entries.len());
    let mut head: Option<UnwindEntry> = None;
    for &entry in entries {
        let same = match head {
            Some(first) => folds(&first, &entry, x86),
            None => false,
        };
        if !same {
            folded.push(entry);
            head = Some(entry);
        }
    }
    folded
}

/// Whether so many entries carry their own FDE's offset that no page could
/// index all of their encodings. lld writes nearly every page regular then.
pub(crate) fn mostly_dwarf(entries: &[UnwindEntry], x86: bool) -> bool {
    let dwarf = if x86 { UNWIND_X86_64_MODE_DWARF } else { UNWIND_ARM64_MODE_DWARF };
    let mut left = ENCODINGS;
    for entry in entries {
        if entry.encoding & UNWIND_MODE_MASK == dwarf {
            left -= 1;
            if left == 0 {
                return true;
            }
        }
    }
    false
}

pub(crate) fn regular_pages(count: usize) -> Vec<Page> {
    let mut pages = Vec::with_capacity(count.div_ceil(PAGE_ENTRIES));
    let mut left = count;
    while left > PAGE_ENTRIES {
        pages.push(Page::Regular { count: PAGE_ENTRIES });
        left -= PAGE_ENTRIES;
    }
    if left != 0 {
        pages.push(Page::Regular { count: left });
    }
    pages
}

/// Sorts the commonest encoding first, and ties by the smaller encoding.
fn rank(encoding: u32, count: u32) -> u64 {
    (u64::from(u32::MAX - count) << 32) | u64::from(encoding)
}

pub(crate) fn common_encodings(entries: &[UnwindEntry]) -> Vec<u32> {
    let mut encodings: Vec<u32> = Vec::with_capacity(entries.len());
    for entry in entries {
        encodings.push(entry.encoding);
    }
    encodings.sort_unstable();
    let mut ranks: Vec<u64> = Vec::new();
    let (mut last, mut count) = (0, 0u32);
    for &encoding in &encodings {
        if count != 0 && encoding != last {
            ranks.push(rank(last, count));
            count = 0;
        }
        last = encoding;
        count = count.saturating_add(1);
    }
    if count != 0 {
        ranks.push(rank(last, count));
    }
    ranks.sort_unstable();
    ranks.truncate(COMMON_ENCODINGS);
    let mut common = Vec::with_capacity(ranks.len());
    for &rank in &ranks {
        common.push(rank as u32);
    }
    common
}

/// Twice as many slots as a page has indexes, so a probe soon ends.
const SLOTS: usize = 2 * ENCODINGS;

/// The index of `encoding` in `known`, or the slot to note it in. A slot
/// holds one more than an index, or zero.
fn find(slots: &[u16; SLOTS], known: &[u32], encoding: u32) -> Result<usize, usize> {
    let mut at = (encoding.wrapping_mul(0x9e37_79b1) >> 23) as usize;
    for _ in 0..SLOTS {
        let next = usize::from(slots[at]);
        if next == 0 {
            break;
        }
        if next <= known.len() && known[next - 1] == encoding {
            return Ok(next - 1);
        }
        at = (at + 1) % SLOTS;
    }
    Err(at)
}

/// Give each page entries while they fit its words, lie within 24 bits of
/// its first function, and find an encoding index. A page that would hold
/// fewer entries this way than a regular page is written regular, as lld does.
pub(crate) fn pages(entries: &[UnwindEntry], common: &[u32]) -> Vec<Page> {
    let mut known: Vec<u32> = Vec::with_capacity(ENCODINGS);
    let mut common_slots = [0u16; SLOTS];
    for &encoding in common {
        if let Err(at) = find(&common_slots, &known, encoding) {
            common_slots[at] = known.len() as u16 + 1;
        }
        known.push(encoding);
    }
    let mut pages: Vec<Page> = Vec::new();
    let mut rest = entries;
    while !rest.is_empty() {
        let indexes = fill(rest, &mut known, common_slots);
        let page = if indexes.len() < rest.len() && indexes.len() < PAGE_ENTRIES {
            Page::Regular { count: PAGE_ENTRIES.min(rest.len()) }
        } else {
            let mut locals = Vec::with_capacity(known.len() - common.len());
            locals.extend_from_slice(&known[common.len()..]);
            Page::Compressed { locals, indexes }
        };
        known.truncate(common.len());
        rest = &rest[page.count()..];
        pages.push(page);
    }
    pages
}

pub(crate) fn all_regular(pages: &[Page]) -> bool {
    for page in pages {
        if let Page::Compressed { .. } = page {
            return false;
        }
    }
    true
}

/// The encoding indexes of the first entries of `rest`, as many as one page
/// holds. Encodings that the page adds go at the end of `known`.
fn fill(rest: &[UnwindEntry], known: &mut Vec<u32>, mut slots: [u16; SLOTS]) -> Vec<u8> {
    let first = rest[0].func_off;
    let mut indexes: Vec<u8> = Vec::with_capacity(PAGE_WORDS.min(rest.len()));
    let mut words = PAGE_WORDS;
    for entry in rest {
        if entry.func_off - first >= OFFSET_MASK {
            break;
        }
        match find(&slots, known, entry.encoding) {
            Ok(index) => {
                if words < 1 {
                    break;
                }
                words -= 1;
                indexes.push(index as u8);
            }
            Err(at) => {
                if words < 2 || known.len() >= ENCODINGS {
                    break;
                }
                words -= 2;
                indexes.push(known.len() as u8);
                known.push(entry.encoding);
                slots[at] = known.len() as u16;
            }
        }
    }
    indexes
}
