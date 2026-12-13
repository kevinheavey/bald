use bald_binary_read::{read_u16_le, read_u32_le, read_u64_le};
use bald_macho_chain_encoding::{
    DYLD_CHAINED_PTR_64_OFFSET, DYLD_CHAINED_PTR_ARM64E_USERLAND, DYLD_CHAINED_PTR_START_MULTI,
    DYLD_CHAINED_PTR_START_NONE,
};
use bald_macho_incr_image::image::OutputImage;
mod grow;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct StartsIndex(usize);
impl StartsIndex {
    pub fn index(self) -> usize {
        self.0
    }
}
#[derive(Clone, Copy)]
struct SegmentRoot(usize);
pub struct SegmentStarts {
    pub offset: u64,
    pub page_size: u64,
    page_count: usize,
    starts: usize,
    pub arm64e: bool,
    end: usize,
    root: SegmentRoot,
    shift: u32,
}

#[inline]
pub fn page_of(segments: &[SegmentStarts], base: u64, address: u64) -> Option<(StartsIndex, u64)> {
    let offset = address.checked_sub(base)?;
    segments.iter().enumerate().find_map(|(index, segment)| {
        let page = offset.checked_sub(segment.offset)? >> segment.shift;
        (page < segment.page_count as u64).then_some((StartsIndex(index), page))
    })
}

/// Cache the last page while locating runs of nearby fixups.
#[inline]
pub fn lookup(segments: &[SegmentStarts], base: u64) -> impl FnMut(u64) -> Option<(StartsIndex, u64)> + '_ {
    let mut previous_page = None;
    move |address| {
        if let Some((start, end, page)) = previous_page
            && start <= address
            && address < end
        {
            return Some(page);
        }
        let page = page_of(segments, base, address)?;
        let segment = &segments[page.0.index()];
        let start = base.checked_add(segment.offset)?.checked_add(page.1.checked_mul(segment.page_size)?)?;
        let end = start.checked_add(segment.page_size)?;
        previous_page = Some((start, end, page));
        Some(page)
    }
}

/// Directory offsets are tied to the blob that was parsed after any growth.
///
/// ```compile_fail,E0061
/// use bald_macho_incr_chain_pages::{Directory, StartsIndex};
/// fn read(dir: &Directory<'_>, index: StartsIndex, other: &[u8]) {
///     let _ = dir.chains(index, other, 0);
/// }
/// ```
pub struct Directory<'a> {
    segments: Vec<SegmentStarts>,
    blob: &'a mut Vec<u8>,
}

/// Import growth only changes header fields and the suffix after the starts.
pub struct Imports<'a>(&'a mut Vec<u8>);
impl Imports<'_> {
    pub fn extend(self, requests: &[bald_macho_incr_chain_imports::Request<'_>]) -> Result<Vec<u32>, String> {
        bald_macho_incr_chain_imports::extend(self.0, requests)
    }
}

impl Directory<'_> {
    /// Keep a page lookup over the same segments while extending imports.
    pub fn parts(&mut self) -> (&[SegmentStarts], Imports<'_>) {
        (&self.segments, Imports(self.blob))
    }

    pub fn segment(&self, index: StartsIndex) -> &SegmentStarts {
        &self.segments[index.0]
    }

    pub fn chains(&self, index: StartsIndex, page: u64) -> Result<PageChains<'_>, String> {
        self.segment(index).chains(self.blob, page)
    }

    pub fn set_start(&mut self, index: StartsIndex, page: u64, start: u16) {
        use bald_binary_read::endian::{ByteOrder, Le};
        let segment = self.segment(index);
        assert!(page < segment.page_count as u64);
        let at = segment.starts + page as usize * 2;
        Le::put_at(self.blob, at, start);
    }
}

pub fn prepare<'a>(
    blob: &'a mut Vec<u8>,
    image: &OutputImage,
    addresses: impl Iterator<Item = u64>,
) -> Result<Directory<'a>, String> {
    let segments = parse(blob, image)?;
    let mut required = vec![0u16; image.segments.len()];
    let mut shifts = vec![image.head.arch().page().trailing_zeros(); image.segments.len()];
    for segment in &segments {
        required[segment.root.0] = segment.page_count as u16;
        shifts[segment.root.0] = segment.shift;
    }
    let old_counts = required.clone();
    let mut previous = None;
    for address in addresses {
        let (index, start, end) = match previous {
            Some((index, start, end)) if start <= address && address < end => (index, start, end),
            _ => image
                .segments
                .iter()
                .enumerate()
                .find_map(|(index, segment)| {
                    let end = segment.vmaddr.checked_add(segment.filesize)?;
                    (segment.vmaddr <= address && address < end).then_some((index, segment.vmaddr, end))
                })
                .ok_or("new fixup is outside the file-backed image")?,
        };
        previous = Some((index, start, end));
        let pages = ((address - start) >> shifts[index]) + 1;
        required[index] = required[index].max(u16::try_from(pages).map_err(|_| "too many chained pages")?);
    }
    if required == old_counts {
        return Ok(Directory { segments, blob });
    }
    let arm64e = image.head.arm64e();
    for (index, pages) in required.into_iter().enumerate() {
        if pages > old_counts[index] {
            let old = segments.iter().find(|segment| segment.root.0 == index);
            grow::grow(
                blob,
                index,
                pages,
                image.segments[index].vmaddr.checked_sub(image.base()).ok_or("fixup is before image base")?,
                old.map_or(image.head.arch().page(), |segment| segment.page_size),
                old.map_or(arm64e, |segment| segment.arm64e),
            )?;
        }
    }
    Ok(Directory { segments: parse(blob, image)?, blob })
}

fn parse(blob: &[u8], image: &OutputImage) -> Result<Vec<SegmentStarts>, String> {
    let starts = read_u32_le(blob, 4).ok_or("bad chained starts")? as usize;
    let imports = read_u32_le(blob, 8).ok_or("bad chained imports")? as usize;
    let symbols = read_u32_le(blob, 12).ok_or("bad chained symbols")? as usize;
    let count = read_u32_le(blob, starts).ok_or("bad chained segment count")? as usize;
    let root_end = starts
        .checked_add(4)
        .and_then(|at| count.checked_mul(4)?.checked_add(at))
        .ok_or("chained segment index overflows")?;
    // The import writer updates the 28-byte header and splices at imports.
    if starts < 28 || count != image.segments.len() || root_end > imports || imports > symbols || symbols > blob.len() {
        return Err("chained segment index does not describe the image".into());
    }
    let mut segments = Vec::new();
    for index in 0..count {
        let info = read_u32_le(blob, starts + 4 + index * 4).ok_or("bad chained segment")? as usize;
        if info == 0 {
            continue;
        }
        let at = starts.checked_add(info).ok_or("chained segment offset overflows")?;
        let size = read_u32_le(blob, at).ok_or("bad chained segment")? as usize;
        let page_size = u64::from(read_u16_le(blob, at + 4).ok_or("bad chained page size")?);
        let pages = usize::from(read_u16_le(blob, at + 20).ok_or("bad chained page count")?);
        if at < root_end
            || at.checked_add(size).is_none_or(|end| end > imports)
            || size < 22 + pages * 2
            || !page_size.is_power_of_two()
        {
            return Err("invalid chained segment geometry".into());
        }
        let arm64e = match read_u16_le(blob, at + 6) {
            Some(DYLD_CHAINED_PTR_64_OFFSET) => false,
            Some(DYLD_CHAINED_PTR_ARM64E_USERLAND) => true,
            _ => return Err("unsupported chained pointer format".into()),
        };
        segments.push(SegmentStarts {
            offset: read_u64_le(blob, at + 8).ok_or("bad chained segment offset")?,
            page_size,
            page_count: pages,
            starts: at + 22,
            arm64e,
            end: at + size,
            root: SegmentRoot(index),
            shift: page_size.trailing_zeros(),
        });
    }
    let mut spans: Vec<_> = segments.iter().map(|segment| (segment.starts - 22, segment.end)).collect();
    spans.sort_unstable();
    if spans.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return Err("chained segment records overlap".into());
    }
    Ok(segments)
}

// In an overflow list the high bit terminates the list. Only a page
// start word can encode a list index or the NONE sentinel.
enum PageStart {
    Empty,
    Single(u16),
    Overflow(u16),
}
impl PageStart {
    #[inline]
    fn decode(word: u16) -> Self {
        if word == DYLD_CHAINED_PTR_START_NONE {
            Self::Empty
        } else if word & DYLD_CHAINED_PTR_START_MULTI == 0 {
            Self::Single(word)
        } else {
            Self::Overflow(word & !DYLD_CHAINED_PTR_START_MULTI)
        }
    }
}

pub struct PageChains<'a> {
    blob: &'a [u8],
    next: NextChain,
    end: usize,
}

/// Where a page's next chain start comes from.
#[derive(Clone, Copy)]
enum NextChain {
    Done,
    Single(u16),
    /// The overflow list entry at this blob offset.
    Overflow(usize),
}

impl Iterator for PageChains<'_> {
    type Item = Result<u16, String>;
    fn next(&mut self) -> Option<Self::Item> {
        let at = match std::mem::replace(&mut self.next, NextChain::Done) {
            NextChain::Done => return None,
            NextChain::Single(start) => return Some(Ok(start)),
            NextChain::Overflow(at) => at,
        };
        if at.checked_add(2).is_none_or(|end| end > self.end) {
            return Some(Err("unterminated chained page overflow list".into()));
        }
        let Some(word) = read_u16_le(self.blob, at) else {
            return Some(Err("bad chained page overflow".into()));
        };
        if word & DYLD_CHAINED_PTR_START_MULTI == 0 {
            self.next = NextChain::Overflow(at + 2);
        }
        Some(Ok(word & !DYLD_CHAINED_PTR_START_MULTI))
    }
}
impl SegmentStarts {
    /// Common single-chain pages allocate nothing. Overflow indexes are relative
    /// to page_start[0], and their high bit marks the last overflow entry.
    fn chains<'a>(&self, blob: &'a [u8], page: u64) -> Result<PageChains<'a>, String> {
        let page = usize::try_from(page).map_err(|_| "chain page index exceeds usize")?;
        if page >= self.page_count {
            return Err("chain page is outside its segment".into());
        }
        let value = read_u16_le(blob, self.starts + page * 2).ok_or("bad chained page start")?;
        let next = match PageStart::decode(value) {
            PageStart::Empty => NextChain::Done,
            PageStart::Single(start) => NextChain::Single(start),
            PageStart::Overflow(entry) => {
                let index = usize::from(entry);
                if index < self.page_count {
                    return Err("chain overflow index overlaps page starts".into());
                }
                NextChain::Overflow(self.starts + index * 2)
            }
        };
        Ok(PageChains { blob, next, end: self.end })
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
mod proofs;
