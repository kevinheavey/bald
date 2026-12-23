use anyhow::Result;
use memmap2::MmapMut;
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};
use std::ops::{Deref, DerefMut, Range};

const RECORD_BYTES: usize = 64;

/// Compare in the original groups of 64 bytes, even at worker
/// boundaries. Large equal ranges need just one comparison.
fn update_records(destination: &mut [u8], source: &[u8]) -> usize {
    if destination == source {
        return 0;
    }
    let mut written = 0;
    for (old, new) in destination.chunks_mut(RECORD_BYTES).zip(source.chunks(RECORD_BYTES)) {
        if old != new {
            old.copy_from_slice(new);
            written += new.len();
        }
    }
    written
}

pub struct Image {
    map: MmapMut,
    pub sparse: bool,
    retained: usize,
    written: usize,
    cleared: usize,
}
impl Image {
    pub fn new(map: MmapMut, sparse: bool) -> Self {
        Self { map, sparse, retained: 0, written: 0, cleared: 0 }
    }

    /// Have the writers of a large fresh output fault its page cache in large
    /// folios, where the file system has them (`bald_large_folio_output`),
    /// for as long as the guard lives. Not for an image that will be
    /// compressed (no `file`): its tables wait elsewhere, and a folio dirties
    /// the holes they leave (Godot debug with zstd: 2.3 s, not 1.5).
    #[must_use = "keep the guard until the parallel writers have finished"]
    pub fn fault_large_folios(&self, file: Option<&std::fs::File>) -> impl Drop + use<> {
        let eligible = !self.sparse
            && self.len() >= 2 << 20
            && !bald_execution::embedded()
            && file.is_some_and(bald_large_folio_output::large_folios);
        #[cfg(target_os = "linux")]
        if eligible {
            let _ = self.map.advise(memmap2::Advice::HugePage);
        }
        bald_memory_advice::output_folios_if(move || eligible)
    }

    /// Return the original mapping for the compressed result and leave
    /// zeroed, demand-paged storage for the raw layout. Deferred tables
    /// reserve address space but do not require a second physical copy.
    #[cfg(target_os = "linux")]
    pub fn stage_compression(&mut self, deferred: usize) -> Option<Self> {
        // Limit the mapping to 2 GiB and the raw data we write to 512 MiB.
        // On allocation failure keep the normal in-place writer.
        if !self.sparse || self.len() > 2 << 30 || self.len().checked_sub(deferred)? > 512 << 20 {
            return None;
        }
        let map = MmapMut::map_anon(self.len()).ok()?;
        let _ = map.advise(memmap2::Advice::HugePage);
        Some(std::mem::replace(self, Self::new(map, false)))
    }

    /// Source contributions are compared as units; encoded tables use small
    /// records so a single changed symbol does not dirty the whole table.
    #[inline]
    pub fn copy<const TABLE: bool>(&mut self, range: Range<usize>, source: &[u8]) {
        if !self.sparse {
            self.map[range].copy_from_slice(source);
            return;
        }
        if !TABLE {
            if self.map[range.clone()] == *source {
                self.retained += source.len();
            } else {
                self.map[range].copy_from_slice(source);
                self.written += source.len();
            }
            return;
        }
        let written = update_records(&mut self.map[range], source);
        self.account(source.len(), written);
    }
    pub(super) fn account(&mut self, total: usize, written: usize) {
        self.retained += total - written;
        self.written += written;
    }

    /// Keep the sparse comparison granularity when sharing a table.
    pub fn copy_relocations(&mut self, par: &bald_par::Par, range: Range<usize>, source: &[u8]) {
        assert_eq!(range.len(), source.len());
        if !self.sparse {
            bald_output_build::copy_partial_table(par, &mut self.map[range], source);
            return;
        }
        let Some(chunk) =
            bald_output_policy::output::PRODUCTION.large_section_copy_chunk(source.len(), rayon::current_num_threads)
        else {
            self.copy::<true>(range, source);
            return;
        };
        let chunk = chunk.next_multiple_of(RECORD_BYTES);
        let written = par
            .chunks_mut(&mut self.map[range], chunk)
            .zip(par.chunks(source, chunk))
            .map(|(dst, src)| update_records(dst, src))
            .sum();
        self.account(source.len(), written);
    }
    fn zero(&mut self, range: Range<usize>) {
        let bytes = &mut self.map[range];
        if bytes.iter().any(|&byte| byte != 0) {
            bytes.fill(0);
            self.cleared += bytes.len();
        }
    }
    /// Clear only the complement of this generation's defined spans. All
    /// ranges are validated before mutation; overlaps are merged by the scan.
    pub fn gaps(&mut self, bounds: Range<usize>, mut spans: Vec<Range<usize>>) -> Result<()> {
        if !self.sparse {
            return Ok(());
        }
        spans.sort_unstable_by_key(|span| (span.start, span.end));
        self.gaps_sorted(bounds, spans.iter().cloned())
    }
    pub(crate) fn gaps_sorted(
        &mut self,
        bounds: Range<usize>,
        spans: impl Iterator<Item = Range<usize>> + Clone,
    ) -> Result<()> {
        if !self.sparse {
            return Ok(());
        }
        self.map
            .get(bounds.clone())
            .ok_or_else(|| bald_error::implementation::missing("partial output gap bounds exceed image"))?;
        let mut previous = bounds.start;
        for span in spans.clone() {
            if span.start < previous || span.end < span.start || span.end > bounds.end {
                return Err(bald_error::implementation::literal(
                    "partial output occupied span exceeds its bounds or is unsorted",
                ));
            }
            previous = span.start;
        }
        let mut at = bounds.start;
        for span in spans {
            if span.start > at {
                self.zero(at..span.start);
            }
            at = at.max(span.end);
        }
        if at < bounds.end {
            self.zero(at..bounds.end);
        }
        Ok(())
    }
    pub fn report(&self) {
        if self.sparse {
            eprintln!(
                "bald: incremental ELF partial copies: retained {} bytes, wrote {} bytes, cleared {} bytes",
                self.retained, self.written, self.cleared
            );
        }
    }
}
impl Deref for Image {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.map
    }
}
impl DerefMut for Image {
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.map
    }
}

#[cfg(test)]
mod tests {
    use super::Image;
    use memmap2::MmapMut;

    #[cfg(target_os = "linux")]
    #[test]
    fn staging_preserves_old_bytes_and_provides_zeroed_scratch() {
        let mut image = Image::new(MmapMut::map_anon(8192).unwrap(), true);
        image.fill(0x61);
        assert!(image.stage_compression(image.len() + 1).is_none());
        let old = image.stage_compression(0).unwrap();
        assert!(old.sparse);
        assert!(!image.sparse);
        assert_eq!(old.len(), image.len());
        assert!(image.iter().all(|&b| b == 0));
        image.fill(0x39);
        assert!(old.iter().all(|&b| b == 0x61));
        assert!(image.stage_compression(0).is_none());
    }

    #[test]
    fn sparse_tables_only_write_changed_records() {
        let mut map = MmapMut::map_anon(256).unwrap();
        map.fill(0x55);
        let mut image = Image::new(map, true);
        let mut source = [0x55; 192];
        source[80] = 0x77;
        image.copy::<true>(32..224, &source);
        assert_eq!(image[112], 0x77);
        assert_eq!(image.retained, 128);
        assert_eq!(image.written, 64);
        assert!(image[..32].iter().all(|&byte| byte == 0x55));
        assert!(image[224..].iter().all(|&byte| byte == 0x55));
    }

    #[test]
    fn large_sparse_copies_preserve_serial_byte_counts_and_partial_groups() {
        let size = (16 << 20) + 77;
        let mut source = vec![0u8; size];
        // Two workers propose (1 MiB + 5) chunks before rounding.
        // Change both sides of a 64-byte boundary and the short tail.
        for at in [0, (1 << 20) - 1, 1 << 20, size - 1] {
            source[at] = 0xfe;
        }
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let mut image = Image::new(MmapMut::map_anon(size + 2).unwrap(), true);
            image.copy_relocations(par, 1..1 + size, &source);
            assert_eq!(image[0], 0);
            assert_eq!(&image[1..size + 1], &source);
            assert_eq!(image[size + 1], 0);
            assert_eq!(image.written, 3 * 64 + 13);
            assert_eq!(image.retained, size - image.written);
            image.copy_relocations(par, 1..1 + size, &source);
            assert_eq!(image.written, 3 * 64 + 13);
            assert_eq!(image.retained, 2 * size - image.written);
        });
    }

    #[test]
    fn sparse_input_spans_charge_entire_contributions_even_when_overlapping() {
        bald_test_support_par::par(|par| {
            let mut image = Image::new(MmapMut::map_anon(16).unwrap(), true);
            image.fill(b'.');
            crate::copy_spans(par, &mut image, vec![(11..15, b"...."), (1..5, b"...X")]);
            assert_eq!((image.retained, image.written), (4, 4));
            crate::copy_spans(par, &mut image, vec![(4..7, b"abc"), (2..7, b"..abc")]);
            assert_eq!((image.retained, image.written), (9, 7));
            assert_eq!(&*image, b"....abc.........");
        });
    }

    #[test]
    fn gaps_merge_overlaps_and_clear_removed_contents() {
        let mut map = MmapMut::map_anon(32).unwrap();
        map.fill(0xaa);
        let mut image = Image::new(map, true);
        image.gaps(4..28, vec![16..20, 8..12, 10..18]).unwrap();
        assert_eq!(&image[..4], &[0xaa; 4]);
        assert_eq!(&image[4..8], &[0; 4]);
        assert_eq!(&image[8..20], &[0xaa; 12]);
        assert_eq!(&image[20..28], &[0; 8]);
        assert_eq!(&image[28..], &[0xaa; 4]);
        assert_eq!(image.cleared, 12);
        let previous = image.to_vec();
        assert!(image.gaps(0..32, vec![0..8, 4..33]).is_err());
        assert_eq!(&*image, previous);
    }
}
