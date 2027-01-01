use crate::image::read_exact_at;
use bald_failure::Failure;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::fs::File;

/// The code-signing page size, which the overlay's pages match.
pub const PAGE: u64 = 1 << bald_macho_types::CS_PAGE_SIZE_LOG2;

/// A loaded page: the file's bytes when they were read without a map (to
/// tell whether the patch changed them), and the bytes as the patch leaves
/// them. A borrowed page was compared and found changed when inserted.
type Page<'i> = (Option<Vec<u8>>, Cow<'i, [u8]>);

/// Only this phase can be passed to the link-edit rebuilder and signer.
pub type LinkeditOverlay<'f, 'i> = Overlay<'f, 'i, true>;

pub struct Overlay<'f, 'i, const LINKEDIT: bool = false> {
    file: &'f File,
    /// Writes must stay below this: the old file's link-edit data, which
    /// the patch rebuilds separately.
    limit: u64,
    /// The old file's length: pages past it read as zeros.
    file_len: u64,
    mapped: Option<std::sync::Arc<memmap2::Mmap>>,
    /// Read and compare a whole page an unmapped write replaces, rather
    /// than counting it changed unread.
    compare_unmapped: bool,
    pages: BTreeMap<u64, Page<'i>>,
}

impl<'f, 'i> Overlay<'f, 'i, false> {
    /// A cached partial page cannot be reused across a widened limit.
    /// The full linker places __LINKEDIT at a page boundary.
    pub fn into_linkedit(self) -> Option<LinkeditOverlay<'f, 'i>> {
        if !self.limit.is_multiple_of(PAGE) {
            return None;
        }
        Some(Overlay {
            file: self.file,
            limit: u64::MAX,
            file_len: self.file_len,
            mapped: self.mapped,
            compare_unmapped: self.compare_unmapped,
            pages: self.pages,
        })
    }
}

impl<'f, 'i, const LINKEDIT: bool> Overlay<'f, 'i, LINKEDIT> {
    /// Page `index` as the patch leaves it, read from the file if it is
    /// not loaded yet.
    pub fn page_mut(&mut self, index: u64) -> Option<&mut [u8]> {
        let (_, current) = match self.pages.entry(index) {
            Entry::Occupied(page) => page.into_mut(),
            Entry::Vacant(page) => {
                let start = index * PAGE;
                let len = self.limit.checked_sub(start).filter(|&len| len > 0)?.min(PAGE);
                let mut bytes = vec![0; len as usize];
                let present = self.file_len.saturating_sub(start).min(len) as usize;
                if let Some(mapped) = &self.mapped {
                    if present != 0 {
                        bytes[..present].copy_from_slice(mapped.get(start as usize..start as usize + present)?);
                    }
                } else {
                    read_exact_at(self.file, &mut bytes[..present], start).ok()?;
                }
                // A page the old file does not wholly hold is always written,
                // so that the file grows without holes.
                let before = (self.mapped.is_none() && present == bytes.len()).then(|| bytes.clone());
                page.insert((before, Cow::Owned(bytes)))
            }
        };
        Some(current.to_mut().as_mut_slice())
    }

    fn write_inner(&mut self, at: u64, bytes: &[u8], input: Option<&'i [u8]>) -> Result<(), Failure> {
        write_chunks::<PAGE>(at, bytes.len(), self.limit, |offset, index, within, done, count| {
            // Do not allocate an overlay for unchanged pages of a large
            // section. Existing overlays still receive writes in order.
            if self.mapped.as_ref().is_some_and(|mapped| {
                !self.pages.contains_key(&index)
                    && mapped.get(offset as usize..offset as usize + count) == Some(&bytes[done..done + count])
            }) {
                return Ok(());
            }
            // A page written whole need not be read first: it counts as
            // changed, as a page past the old end of the file does.
            if within == 0 && count == PAGE as usize && !self.pages.contains_key(&index) {
                let whole = &bytes[done..done + count];
                // A fresh APFS inode must COW every written block. Link-edit
                // tables often rebuild to identical bytes: compare existing
                // pages rather than copying them needlessly. A mapped page
                // was compared above.
                let before = if self.mapped.is_none() && self.compare_unmapped && (index + 1) * PAGE <= self.file_len {
                    let mut before = vec![0; PAGE as usize];
                    read_exact_at(self.file, &mut before, index * PAGE).map_err(|_| Failure::Io)?;
                    if before == whole {
                        return Ok(());
                    }
                    Some(before)
                } else {
                    None
                };
                let after =
                    input.map_or_else(|| Cow::Owned(whole.to_vec()), |input| Cow::Borrowed(&input[done..done + count]));
                self.pages.insert(index, (before, after));
                return Ok(());
            }
            let page = self.page_mut(index).ok_or(Failure::DoesNotFit)?;
            copy_partial(page, within, &bytes[done..done + count])
        })
    }

    /// `len` bytes at file offset `at`, as the patch leaves them.
    pub fn read(&mut self, at: u64, len: usize) -> Option<Vec<u8>> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            let offset = at + out.len() as u64;
            let within = (offset % PAGE) as usize;
            let page = self.page_mut(offset / PAGE)?;
            let count = page.len().checked_sub(within).filter(|&n| n != 0)?.min(len - out.len());
            out.extend_from_slice(&page[within..within + count]);
        }
        Some(out)
    }
}

impl<'f, 'i> Overlay<'f, 'i> {
    /// The incremental patch's overlay: mapped for large outputs, and on
    /// Darwin whole unmapped pages are also compared before a fresh inode
    /// copies them. A map serves the many small reads of a patch (names,
    /// debug-map paths, the symbol and string tables) without a read and a
    /// buffer each, and lets writes of unchanged bytes load no page: on
    /// Linux a dev-build patch of ripgrep spent ~3 ms less on one thread.
    pub fn new(file: &'f File, limit: u64) -> Self {
        let file_len = file.metadata().map_or(0, |metadata| metadata.len());
        // SAFETY: a read-only view of the validated predecessor inode, read
        // until the patch is written: on Darwin into a clone, a different
        // inode; elsewhere into this inode in place, after the last read.
        let mapped = (file_len >= 1 << 20).then(|| unsafe { memmap2::Mmap::map(file) }.ok()).flatten();
        Self::with_map::<{ cfg!(target_os = "macos") }>(file, limit, mapped)
    }

    /// An overlay reading the file through `mapped` where present.
    /// `COMPARE_UNMAPPED` reads each whole page an unmapped write replaces,
    /// so rewriting identical bytes leaves the page unchanged.
    pub fn with_map<const COMPARE_UNMAPPED: bool>(file: &'f File, limit: u64, mapped: Option<memmap2::Mmap>) -> Self {
        let file_len = mapped
            .as_ref()
            .map_or_else(|| file.metadata().map_or(0, |metadata| metadata.len()), |mapped| mapped.len() as u64);
        Self {
            file,
            limit,
            file_len,
            mapped: mapped.map(std::sync::Arc::new),
            compare_unmapped: COMPARE_UNMAPPED,
            pages: BTreeMap::new(),
        }
    }
}

impl<'f, 'i, const LINKEDIT: bool> Overlay<'f, 'i, LINKEDIT> {
    pub fn file(&self) -> &'f File {
        self.file
    }

    /// Page `index` as the patch leaves it, if it is loaded.
    pub fn loaded_mut(&mut self, index: u64) -> Option<&mut [u8]> {
        self.pages.get_mut(&index).map(|(_, current)| current.to_mut().as_mut_slice())
    }

    /// Read the pages that `writes` (file offset, length) touch but do not
    /// cover whole, in parallel, ahead of the writes themselves.
    pub fn preload(&mut self, par: &bald_par::Par, writes: &[(u64, u64)]) -> Result<(), Failure> {
        use rayon::prelude::*;
        let mut wanted = std::collections::BTreeSet::new();
        for &(at, len) in writes {
            let end = at + len;
            for index in [at / PAGE, end.saturating_sub(1) / PAGE] {
                let page_start = index * PAGE;
                let whole = at <= page_start && page_start + PAGE <= end;
                if !whole && !self.pages.contains_key(&index) && (index + 1) * PAGE <= self.limit {
                    wanted.insert(index);
                }
            }
        }
        let (file, file_len, mapped) = (self.file, self.file_len, &self.mapped);
        let wanted: Vec<_> = wanted.into_iter().collect();
        let loaded: Vec<(u64, Vec<u8>)> = {
            par.iter(&wanted)
                .map(|&index| {
                    let start = index * PAGE;
                    let mut bytes = vec![0; PAGE as usize];
                    let present = file_len.saturating_sub(start).min(PAGE) as usize;
                    if let Some(mapped) = mapped {
                        if present != 0 {
                            bytes[..present].copy_from_slice(mapped.get(start as usize..start as usize + present)?);
                        }
                    } else {
                        read_exact_at(file, &mut bytes[..present], start).ok()?;
                    }
                    Some((index, bytes))
                })
                .collect::<Option<_>>()
        }
        .ok_or(Failure::Malformed)?;
        for (index, bytes) in loaded {
            let start = index * PAGE;
            let before = (mapped.is_none() && file_len >= start + PAGE).then(|| bytes.clone());
            self.pages.insert(index, (before, Cow::Owned(bytes)));
        }
        Ok(())
    }

    /// Page `index` as the patch leaves it, if it is loaded.
    pub fn page_bytes(&self, index: u64) -> Option<&[u8]> {
        self.pages.get(&index).map(|(_, current)| current.as_ref())
    }

    pub fn write(&mut self, at: u64, bytes: &[u8]) -> Result<(), Failure> {
        self.write_inner(at, bytes, None)
    }

    /// As `write`, comparing and copying a long run of pages on all threads.
    pub fn write_apart(&mut self, par: &bald_par::Par, at: u64, bytes: &[u8]) -> Result<(), Failure> {
        use rayon::prelude::*;
        let end = at.checked_add(bytes.len() as u64).ok_or(Failure::DoesNotFit)?;
        let (first, last) = (at.div_ceil(PAGE), end / PAGE);
        let Some(mapped) = self.mapped.clone().filter(|_| end <= self.limit && first + 64 < last) else {
            return self.write(at, bytes);
        };
        // A retained table can already be exactly this range of the
        // predecessor. A page changed earlier in the patch must still
        // receive the write.
        if mapped.get(at as usize..end as usize).is_some_and(|here| std::ptr::eq(here, bytes))
            && self.untouched(at, bytes.len())
        {
            return Ok(());
        }
        let page = |index: u64| {
            let from = (index * PAGE - at) as usize;
            &bytes[from..from + PAGE as usize]
        };
        // Pages the patch has loaded, few if any, take the write in place.
        let loaded: Vec<u64> = self.pages.range(first..last).map(|(&index, _)| index).collect();
        let changed: Vec<(u64, Vec<u8>)> = (par.into_iter(first..last))
            .filter(|index| loaded.binary_search(index).is_err())
            .filter(|&index| mapped.get((index * PAGE) as usize..((index + 1) * PAGE) as usize) != Some(page(index)))
            .map(|index| (index, page(index).to_vec()))
            .collect();
        self.pages.extend(changed.into_iter().map(|(index, bytes)| (index, (None, Cow::Owned(bytes)))));
        for index in loaded {
            self.write(index * PAGE, page(index))?;
        }
        self.write(at, &bytes[..(first * PAGE - at) as usize])?;
        self.write(last * PAGE, &bytes[(last * PAGE - at) as usize..])
    }

    /// Relocated buffers remain immutable until publication. Borrow whole
    /// pages; a later table or relocation repair copies only its own page.
    pub fn write_borrowed(&mut self, at: u64, bytes: &'i [u8]) -> Result<(), Failure> {
        self.write_inner(at, bytes, Some(bytes))
    }

    pub fn zero(&mut self, at: u64, len: u64) -> Result<(), Failure> {
        self.fill(at, len, false)
    }

    /// Fill a range with zeros, or with x86 traps (0xcc), without allocating.
    pub fn fill(&mut self, at: u64, len: u64, trap: bool) -> Result<(), Failure> {
        if at.checked_add(len).ok_or(Failure::DoesNotFit)? > self.limit {
            return Err(Failure::DoesNotFit);
        }
        // Freed atoms are filled one by one: the two pages are kept, not made per call.
        static PAGES: [[u8; PAGE as usize]; 2] = [[0; PAGE as usize], [0xcc; PAGE as usize]];
        let pattern = &PAGES[usize::from(trap)];
        let mut done = 0;
        while done < len {
            let count = (PAGE - (at + done) % PAGE).min(len - done);
            self.write(at + done, &pattern[..count as usize])?;
            done += count;
        }
        Ok(())
    }

    /// Fill `bytes` from the predecessor file at offset `at`.
    pub fn read_original(&self, at: u64, bytes: &mut [u8]) -> Result<(), Failure> {
        read_exact_at(self.file, bytes, at).map_err(|_| Failure::Io)
    }

    /// The old file's map, which outlives borrows of the overlay: `None`
    /// unmapped.
    pub fn map(&self) -> Option<std::sync::Arc<memmap2::Mmap>> {
        self.mapped.clone()
    }

    /// Let go of the old file's map, once nothing is left to read, and of the
    /// pages that hold what it does. Windows does not shorten a mapped file, as
    /// a patch does after it wrote the last page whole.
    pub fn unmap(&mut self) {
        let pages = std::mem::take(&mut self.pages);
        self.pages = pages.into_iter().filter(|(index, page)| self.is_changed(*index, page)).collect();
        self.mapped = None;
    }

    /// Whether the patch has loaded no page of the `len` bytes at `at`,
    /// which the old file's map then holds as the patch leaves them.
    pub fn untouched(&self, at: u64, len: usize) -> bool {
        let end = (at + len as u64).div_ceil(PAGE);
        at + len as u64 <= self.file_len && self.pages.range(at / PAGE..end).next().is_none()
    }

    /// `len` bytes at `at`, as `read` returns them, without loading pages:
    /// a scan of many places a patch mostly leaves alone keeps the overlay
    /// (and what signing and publication visit) to the pages it writes.
    pub fn peek(&self, at: u64, len: usize) -> Option<Vec<u8>> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            let offset = at + out.len() as u64;
            let (index, within) = (offset / PAGE, (offset % PAGE) as usize);
            let page_len = (index * PAGE + PAGE).min(self.limit).saturating_sub(index * PAGE) as usize;
            let count = page_len.checked_sub(within).filter(|&count| count > 0)?.min(len - out.len());
            if let Some((_, page)) = self.pages.get(&index) {
                out.extend_from_slice(&page[within..within + count]);
                continue;
            }
            let (start, present) = (out.len(), self.file_len.saturating_sub(offset).min(count as u64) as usize);
            out.resize(start + count, 0);
            match &self.mapped {
                Some(mapped) => {
                    out[start..start + present].copy_from_slice(mapped.get(offset as usize..offset as usize + present)?)
                }
                None => read_exact_at(self.file, &mut out[start..start + present], offset).ok()?,
            }
        }
        Some(out)
    }

    fn is_changed(&self, index: u64, (before, after): &Page<'_>) -> bool {
        if matches!(after, Cow::Borrowed(_)) {
            return true;
        }
        let at = index as usize * PAGE as usize;
        before.as_deref().or_else(|| self.mapped.as_ref()?.get(at..at + after.len())) != Some(after.as_ref())
    }

    /// Each loaded page, by index, its bytes, and whether the patch changed
    /// them.
    pub fn loaded(&self) -> impl Iterator<Item = (u64, &[u8], bool)> {
        (self.pages.iter()).map(|(&index, page)| (index, page.1.as_ref(), self.is_changed(index, page)))
    }

    /// Each changed page, by index, and its new bytes.
    pub fn changed(&self) -> impl Iterator<Item = (u64, &[u8])> {
        self.loaded().filter(|&(_, _, changed)| changed).map(|(index, bytes, _)| (index, bytes))
    }

    /// Remove loaded page `index`: its bytes, and whether the patch changed
    /// them.
    pub fn take(&mut self, index: u64) -> Option<(Cow<'i, [u8]>, bool)> {
        let page = self.pages.remove(&index)?;
        let changed = self.is_changed(index, &page);
        Some((page.1, changed))
    }
}

#[inline(always)]
fn copy_partial(page: &mut [u8], within: usize, bytes: &[u8]) -> Result<(), Failure> {
    // A cached last page can still be short after the limit is lifted.
    page.get_mut(within..within + bytes.len()).ok_or(Failure::DoesNotFit)?.copy_from_slice(bytes);
    Ok(())
}

#[inline(always)]
fn write_chunks<const SIZE: u64>(
    at: u64,
    len: usize,
    limit: u64,
    mut write: impl FnMut(u64, u64, usize, usize, usize) -> Result<(), Failure>,
) -> Result<(), Failure> {
    if at.checked_add(len as u64).ok_or(Failure::DoesNotFit)? > limit {
        return Err(Failure::DoesNotFit);
    }
    let mut done = 0;
    while done < len {
        let offset = at + done as u64;
        let within = (offset % SIZE) as usize;
        // The entire write already fits the limit. Every step makes progress.
        let count = (SIZE as usize - within).min(len - done);
        write(offset, offset / SIZE, within, done, count)?;
        done += count;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Overlay, PAGE};
    use std::io::Write as _;

    #[test]
    fn overlapping_writes_at_a_short_final_page() {
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(&vec![7; PAGE as usize + 2]).unwrap();
        let map = Some(unsafe { memmap2::Mmap::map(&file) }.unwrap());
        for mapped in [None, map] {
            let mut overlay = Overlay::with_map::<false>(&file, PAGE + 2, mapped);
            overlay.write(PAGE - 2, b"abc").unwrap();
            overlay.write_borrowed(PAGE - 1, b"xyz").unwrap();
            assert!(overlay.write(PAGE, b"bad").is_err());
            assert!(overlay.write(u64::MAX, b"bad").is_err());
            assert_eq!(overlay.read(PAGE - 3, 5).unwrap(), b"\x07axyz");
            assert!(overlay.read(PAGE + 1, 2).is_none());
            assert!(overlay.read(PAGE + 3, 1).is_none());
            assert!(overlay.into_linkedit().is_none());
        }
    }

    /// Writing on all threads leaves the pages `write` does, through a map
    /// or not, over pages already loaded and past the file's end.
    #[test]
    fn writes_apart_as_it_writes() {
        let mut file = tempfile::tempfile().unwrap();
        let old: Vec<u8> = (0..300 * PAGE + 9).map(|at| (at / 700 % 251) as u8).collect();
        file.write_all(&old).unwrap();
        for (at, len) in [(5, 290 * PAGE + 3), (PAGE, 128 * PAGE), (3 * PAGE + 1, 320 * PAGE), (7, 20)] {
            let mut new: Vec<u8> = (at..at + len).map(|at| old.get(at as usize).copied().unwrap_or(1)).collect();
            for index in (0..new.len()).step_by(9 * PAGE as usize) {
                new[index] ^= 0x55;
            }
            let map = Some(unsafe { memmap2::Mmap::map(&file) }.unwrap());
            for mapped in [None, map] {
                let mut overlays = [(); 2].map(|()| {
                    let mapped = mapped.as_ref().map(|_| unsafe { memmap2::Mmap::map(&file) }.unwrap());
                    let mut overlay = Overlay::with_map::<false>(&file, 400 * PAGE, mapped);
                    overlay.write(20 * PAGE + 9, b"loaded").unwrap();
                    overlay
                });
                overlays[0].write(at, &new).unwrap();
                bald_test_support_par::par(|par| overlays[1].write_apart(par, at, &new)).unwrap();
                let [plain, apart] = overlays;
                assert!(plain.changed().eq(apart.changed()), "{at} {len}");
            }
        }
        let mut short = Overlay::with_map::<false>(&file, 100 * PAGE, None);
        assert!(bald_test_support_par::par(|par| short.write_apart(par, PAGE, &vec![0; 100 * PAGE as usize])).is_err());
    }

    #[test]
    fn a_borrowed_table_must_cover_the_same_unmodified_pages() {
        let mut file = tempfile::tempfile().unwrap();
        let bytes: Vec<u8> = (0..100 * PAGE).map(|at| (at / PAGE) as u8).collect();
        file.write_all(&bytes).unwrap();
        // SAFETY: this test owns the file and only writes the overlay from here on.
        let map = unsafe { memmap2::Mmap::map(&file) }.unwrap();
        let mut overlay = Overlay::with_map::<false>(&file, 100 * PAGE, Some(map));
        let mapped = overlay.map().unwrap();
        let table = &mapped[9..80 * PAGE as usize + 11];
        bald_test_support_par::par(|par| {
            overlay.write_apart(par, 9, table).unwrap();
            assert_eq!(overlay.loaded().count(), 0);
            for at in [9, 20 * PAGE, 80 * PAGE + 10] {
                overlay.write(at, b"x").unwrap();
            }
            overlay.write_apart(par, 9, table).unwrap();
            assert_eq!(overlay.peek(9, table.len()).unwrap(), table);
            assert_eq!(overlay.changed().count(), 0);
            overlay.write_apart(par, PAGE + 9, table).unwrap();
            assert_eq!(overlay.peek(PAGE + 9, table.len()).unwrap(), table);
        });
    }

    #[test]
    fn linkedit_keeps_body_edits_and_failed_writes_do_not_publish() {
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(&vec![7; PAGE as usize + 2]).unwrap();
        let mut body = Overlay::new(&file, PAGE);
        body.write(PAGE - 1, b"x").unwrap();
        assert!(body.write(PAGE, b"y").is_err());
        let mut overlay = body.into_linkedit().unwrap();
        overlay.write(PAGE, b"y").unwrap();
        assert!(overlay.write(u64::MAX, b"z").is_err());
        assert_eq!(overlay.read(PAGE - 1, 2).unwrap(), b"xy");
        let mut original = [0; 2];
        overlay.read_original(PAGE - 1, &mut original).unwrap();
        assert_eq!(original, [7; 2]);
    }

    #[test]
    fn untouched_ranges_are_those_with_no_loaded_page_within_the_file() {
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(&vec![7; 4 * PAGE as usize]).unwrap();
        let mut overlay = Overlay::with_map::<false>(&file, 4 * PAGE, None);
        overlay.write(PAGE + 5, b"x").unwrap();
        assert!(overlay.untouched(0, PAGE as usize));
        assert!(!overlay.untouched(PAGE - 1, 2));
        assert!(!overlay.untouched(PAGE + 100, 10));
        assert!(overlay.untouched(2 * PAGE, 2 * PAGE as usize));
        assert!(!overlay.untouched(3 * PAGE, PAGE as usize + 1), "past the file's end");
    }

    /// A peek sees the patch's writes and the file's bytes, through a map
    /// or not, yet loads no page: only written pages are signed and published.
    #[test]
    fn peeks_read_as_the_patch_leaves_bytes_without_loading_pages() {
        let mut file = tempfile::tempfile().unwrap();
        let bytes: Vec<u8> = (0..3 * PAGE + 100).map(|at| (at % 251) as u8).collect();
        file.write_all(&bytes).unwrap();
        let map = Some(unsafe { memmap2::Mmap::map(&file) }.unwrap());
        for mapped in [None, map] {
            let mut overlay = Overlay::with_map::<false>(&file, 4 * PAGE, mapped);
            overlay.write(PAGE - 2, b"abcd").unwrap();
            let (at, len) = (PAGE - 10, 2 * PAGE as usize + 300);
            let peeked = overlay.peek(at, len).unwrap();
            // Only the two pages the write straddles.
            assert_eq!(overlay.loaded().count(), 2);
            assert_eq!(peeked, overlay.read(at, len).unwrap());
            assert_eq!(&peeked[8..12], b"abcd");
            assert_eq!(peeked[20], bytes[(at + 20) as usize]);
            // Past the file's end, below the limit, pages read as zeros.
            assert!(peeked[(3 * PAGE + 100 - at) as usize..].iter().all(|&byte| byte == 0));
            assert_eq!(overlay.peek(4 * PAGE - 1, 2), None);
        }
    }
}
