impl<'a> Reader<'a> {
    pub fn stream_reserving(&self, par: &Par, index: usize, spare: impl Fn(usize) -> usize) -> Result<Option<Vec<u8>>> {
        let Some(Some((size, pages))) = self.streams.get(index) else {
            return Ok(None);
        };
        let capacity = size.saturating_add(spare(*size));
        // Type and symbol streams run to hundreds of MiB: gather them in parallel.
        if *size >= PARALLEL_BYTES {
            let mut out = Vec::<u8>::with_capacity(capacity);
            // Every block size divides 128 KiB. Schedule bounded runs rather
            // than one job/copy per page; ordinary PDB streams are contiguous
            // except at the reserved free-page maps.
            let group = GROUP_BYTES / self.block_size.0;
            if let Some(source) = &self.source {
                let bs = self.block_size.0;
                let failed = std::sync::atomic::AtomicBool::new(false);
                par.chunks_mut(&mut out.spare_capacity_mut()[..*size], group * bs)
                    .zip(par.chunks(pages, group))
                    .for_each(|(chunk, pages)| {
                        // SAFETY: zeroed, every byte of the chunk is initialized.
                        let chunk: &mut [u8] = unsafe {
                            std::ptr::write_bytes(chunk.as_mut_ptr(), 0, chunk.len());
                            std::slice::from_raw_parts_mut(chunk.as_mut_ptr().cast::<u8>(), chunk.len())
                        };
                        let mut first = 0;
                        while first < pages.len() {
                            let mut end = first + 1;
                            while end < pages.len() && pages[end] == pages[end - 1] + 1 {
                                end += 1;
                            }
                            let start = first * bs;
                            let len = (end * bs).min(chunk.len()) - start;
                            let at = pages[first] as u64 * bs as u64;
                            if source.read(at, &mut chunk[start..start + len]).is_err() {
                                failed.store(true, std::sync::atomic::Ordering::Relaxed);
                                return;
                            }
                            for (k, &page) in pages[first..end].iter().enumerate() {
                                if let Some(whole) = chunk.get(start + k * bs..start + (k + 1) * bs) {
                                    source.note(page as usize, whole);
                                }
                            }
                            first = end;
                        }
                    });
                ensure!(!failed.into_inner(), "cannot read PDB stream {index}");
                // SAFETY: construction checked exactly ceil(size/block_size)
                // pages. The joined jobs initialized every byte of 0..size.
                unsafe { out.set_len(*size) };
                return Ok(Some(out));
            }
            par.chunks_mut(&mut out.spare_capacity_mut()[..*size], group * self.block_size.0)
                .zip(par.chunks(pages, group))
                .for_each(|(chunk, pages)| {
                    #[cfg(kani)]
                    let mut initialized = 0;
                    let mut first = 0;
                    while first < pages.len() {
                        let mut end = first + 1;
                        while end < pages.len() && pages[end] == pages[end - 1] + 1 {
                            end += 1;
                        }
                        let start = first * self.block_size.0;
                        let len = (end * self.block_size.0).min(chunk.len()) - start;
                        let at = pages[first] as usize * self.block_size.0;
                        let source = &self.bytes[at..at + len];
                        // SAFETY: Reader::new checked every source page. The
                        // run ends at a gap or this group's last page. Rayon
                        // lends disjoint destination chunks, and `len` is
                        // bounded by this chunk, including a partial last page.
                        unsafe {
                            std::ptr::copy_nonoverlapping(
                                source.as_ptr(),
                                chunk[start..].as_mut_ptr().cast::<u8>(),
                                len,
                            );
                        }
                        #[cfg(kani)]
                        {
                            assert!(initialized == start);
                            initialized += len;
                        }
                        first = end;
                    }
                    #[cfg(kani)]
                    assert!(initialized == chunk.len());
                });
            // SAFETY: construction checked exactly ceil(size/block_size)
            // pages. The joined jobs initialized every byte of 0..size once.
            unsafe { out.set_len(*size) };
            return Ok(Some(out));
        }
        let mut out = Vec::with_capacity(capacity);
        for &page in pages {
            let at = page as usize * self.block_size.0;
            let length = (*size - out.len()).min(self.block_size.0);
            out.extend_from_slice(&self.bytes[at..at + length]);
        }
        Ok(Some(out))
    }
}
