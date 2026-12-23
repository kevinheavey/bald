//! Link the pointers of a page that a patch changes.

use crate::{DYLD_CHAINED_PTR_START_NONE, Stride, join_link};

/// Why a pointer cannot be linked to the following one on its page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unlinkable {
    /// It shares bytes with that pointer or with the next page.
    Overlap,
    /// It is not a multiple of the format's stride away, or too far.
    Far,
}

/// Link each word to the next. The offsets in `words` are from the start of
/// the page, in order, and no word has a link yet. Gives the page's start.
pub fn link_page(words: &mut [(u64, u64)], arm64e: bool, page_size: u64) -> Result<u16, Unlinkable> {
    for index in 0..words.len() {
        let (offset, word) = words[index];
        let following = if index + 1 < words.len() { Some(words[index + 1].0) } else { None };
        words[index].1 = link(word, offset, distance(offset, following, page_size)?, arm64e)?;
    }
    Ok(if words.is_empty() { DYLD_CHAINED_PTR_START_NONE } else { words[0].0 as u16 })
}

/// Bytes from the pointer at `offset` to the following one, or 0.
fn distance(offset: u64, following: Option<u64>, page_size: u64) -> Result<u64, Unlinkable> {
    if page_size < 8 || offset > page_size - 8 {
        return Err(Unlinkable::Overlap);
    }
    match following {
        Some(following) if following < offset + 8 => Err(Unlinkable::Overlap),
        Some(following) => Ok(following - offset),
        None => Ok(0),
    }
}

fn link(word: u64, offset: u64, distance: u64, arm64e: bool) -> Result<u64, Unlinkable> {
    let stride = if arm64e { 8 } else { 4 };
    if !offset.is_multiple_of(stride) || !distance.is_multiple_of(stride) {
        return Err(Unlinkable::Far);
    }
    let next = distance / stride;
    if arm64e {
        let Some(next) = Stride::<true>::checked(next) else { return Err(Unlinkable::Far) };
        return Ok(join_link(word, next));
    }
    let Some(next) = Stride::<false>::checked(next) else { return Err(Unlinkable::Far) };
    Ok(join_link(word, next))
}

#[test]
fn overlapping_and_straddling_pointers_are_refused() {
    let link = |offsets: &[u64], arm64e| {
        let mut words: Vec<_> = offsets.iter().map(|&offset| (offset, 0)).collect();
        link_page(&mut words, arm64e, 0x1000)
    };
    assert_eq!(link(&[], false), Ok(DYLD_CHAINED_PTR_START_NONE));
    assert_eq!(link(&[0xfec, 0xff8], false), Ok(0xfec));
    assert_eq!(link(&[0xff0, 0xff8], true), Ok(0xff0));
    assert_eq!(link(&[0xffc], false), Err(Unlinkable::Overlap));
    assert_eq!(link(&[8, 12], false), Err(Unlinkable::Overlap));
    assert_eq!(link(&[8, 8], false), Err(Unlinkable::Overlap));
    assert_eq!(link(&[8, 20], true), Err(Unlinkable::Far));
}
