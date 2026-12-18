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
                        chunk.fill(std::mem::MaybeUninit::new(0));
                        // SAFETY: the fill initialized the entire destination.
                        let chunk = unsafe { chunk.assume_init_mut() };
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
            } else {
                par.chunks_mut(&mut out.spare_capacity_mut()[..*size], group * self.block_size.0)
                    .zip(par.chunks(pages, group))
                    .for_each(|(chunk, pages)| {
                        let mut start = 0;
                        let mut first = 0;
                        while first < pages.len() {
                            let mut end = first + 1;
                            while end < pages.len() && pages[end] == pages[end - 1] + 1 {
                                end += 1;
                            }
                            #[cfg(kani)]
                            assert_eq!(start, first * self.block_size.0);
                            let stop = (end * self.block_size.0).min(chunk.len());
                            let at = pages[first] as usize * self.block_size.0;
                            let destination = &mut chunk[start..stop];
                            destination.write_copy_of_slice(&self.bytes[at..at + destination.len()]);
                            start = stop;
                            first = end;
                        }
                        #[cfg(kani)]
                        assert_eq!(start, chunk.len());
                    });
            }
            // SAFETY: the stream has exactly ceil(size/block_size) pages.
            // The joined jobs filled every chunk by reading or copying its
            // page runs. A failed read returned before publication.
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
