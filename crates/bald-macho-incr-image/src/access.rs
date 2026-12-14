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

    fn write_inner(&mut self, at: u64, bytes: &[u8], input: Option<&'i [u8]>) -> Option<()> {
        write_chunks::<PAGE>(at, bytes.len(), self.limit, |offset, index, within, done, count| {
            // Do not allocate an overlay for unchanged pages of a large
            // section. Existing overlays still receive writes in order.
            if self.mapped.as_ref().is_some_and(|mapped| {
                !self.pages.contains_key(&index)
                    && mapped.get(offset as usize..offset as usize + count) == Some(&bytes[done..done + count])
            }) {
                return Some(());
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
                    read_exact_at(self.file, &mut before, index * PAGE).ok()?;
                    if before == whole {
                        return Some(());
                    }
                    Some(before)
                } else {
                    None
                };
                let after =
                    input.map_or_else(|| Cow::Owned(whole.to_vec()), |input| Cow::Borrowed(&input[done..done + count]));
                self.pages.insert(index, (before, after));
                return Some(());
            }
            let page = self.page_mut(index)?;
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
