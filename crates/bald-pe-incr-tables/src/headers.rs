use bald_binary_read::{read_u16_le, read_u32_le};
pub const DIRECTORY_EXCEPTION: usize = 3;
pub const DIRECTORY_BASERELOC: usize = 5;
pub const DIRECTORY_DEBUG: usize = 6;

#[derive(Clone, Debug)]
pub struct SectionHeader {
    /// File offset of the header itself.
    pub at: usize,
    pub name: [u8; 8],
    pub virtual_size: u32,
    pub rva: u32,
    pub raw_size: u32,
    pub raw_offset: u32,
}

#[derive(Clone, Debug)]
pub struct Headers {
    pub machine: u16,
    pub pe32: bool,
    /// File offset of the optional header.
    pub optional: usize,
    pub section_alignment: u32,
    pub file_alignment: u32,
    pub dll_characteristics: u16,
    pub sections: Vec<SectionHeader>,
}

impl Headers {
    /// The first physical section starting exactly at this output RVA.
    #[inline]
    pub fn section_at(&self, rva: u64) -> Option<(usize, &SectionHeader)> {
        // An image can have thousands, in order but for what a patch added.
        let at = self.sections.partition_point(|header| u64::from(header.rva) < rva);
        let found = self.sections.get(at).filter(|header| u64::from(header.rva) == rva);
        found
            .map(|header| (at, header))
            .or_else(|| self.sections.iter().enumerate().find(|(_, header)| u64::from(header.rva) == rva))
    }

    /// Bound the aligned extent at the next higher RVA, regardless of header order.
    #[inline]
    pub fn mapped_capacity(&self, header: &SectionHeader, extent: u32) -> u64 {
        let mapped = u64::from(extent).next_multiple_of(u64::from(self.section_alignment.max(1)));
        let next = self
            .sections
            .iter()
            .filter(|h| h.rva > header.rva)
            .map(|h| u64::from(h.rva - header.rva))
            .min()
            .unwrap_or(u64::MAX);
        mapped.min(next)
    }

    /// The virtual size of a section of `size` bytes whose contents now take
    /// `needed`. Even one that `shrinks` keeps a byte of its last page, as
    /// Windows loads no image with a gap before the next section.
    #[inline]
    pub fn resized_in_place(&self, size: u64, needed: u64, shrinks: bool) -> u64 {
        let align = u64::from(self.section_alignment.max(1));
        match (shrinks, needed) {
            (false, _) => size.max(needed),
            (true, 0) => 0,
            (true, _) => needed.max(size.saturating_sub(1) / align * align + 1),
        }
    }

    /// Initialized bytes that fit both virtual and physical bounds.
    #[inline]
    pub fn backed_capacity(&self, header: &SectionHeader) -> u64 {
        u64::from(header.raw_size).min(self.mapped_capacity(header, header.virtual_size))
    }

    pub fn entry_file_offset(&self, image: &[u8]) -> Option<usize> {
        let rva = read_u32_le(image, self.optional + 16)?;
        (rva != 0).then_some(())?;
        usize::try_from(self.file_offset(u64::from(rva))?).ok()
    }

    /// [`Self::parse`] of an image that need not be in memory.
    pub fn read(image: &(impl bald_file_ranges::Ranges + ?Sized)) -> Option<Headers> {
        let coff = u32::from_le_bytes(image.array(0x3c)?) as usize + 4;
        let sections = usize::from(u16::from_le_bytes(image.array(coff + 2)?));
        let optional = usize::from(u16::from_le_bytes(image.array(coff + 16)?));
        Self::parse(&image.range(0, coff + 20 + optional + sections * 40)?)
    }

    pub fn parse(image: &[u8]) -> Option<Headers> {
        let pe = read_u32_le(image, 0x3c)? as usize;
        if image.get(pe..pe + 4)? != b"PE\0\0" {
            return None;
        }
        let coff = pe + 4;
        let machine = read_u16_le(image, coff)?;
        let count = usize::from(read_u16_le(image, coff + 2)?);
        let optional = coff + 20;
        let size = usize::from(read_u16_le(image, coff + 16)?);
        let pe32 = match read_u16_le(image, optional)? {
            0x10b if size >= 224 => true,
            0x20b if size >= 240 => false,
            _ => return None,
        };
        let mut sections = Vec::with_capacity(count);
        for i in 0..count {
            let at = optional + size + i * 40;
            sections.push(SectionHeader {
                at,
                name: image.get(at..at + 8)?.try_into().ok()?,
                virtual_size: read_u32_le(image, at + 8)?,
                rva: read_u32_le(image, at + 12)?,
                raw_size: read_u32_le(image, at + 16)?,
                raw_offset: read_u32_le(image, at + 20)?,
            });
        }
        Some(Headers {
            machine,
            pe32,
            optional,
            section_alignment: read_u32_le(image, optional + 32)?,
            file_alignment: read_u32_le(image, optional + 36)?,
            dll_characteristics: read_u16_le(image, optional + 70)?,
            sections,
        })
    }

    /// A COFF overlay directly following all the current raw sections.
    pub fn overlay_start(&self, image: &[u8]) -> Option<usize> {
        let pointer = read_u32_le(image, self.optional - 12)? as usize;
        let end = self
            .sections
            .iter()
            .map(|s| u64::from(s.raw_offset) + u64::from(s.raw_size))
            .max()
            .unwrap_or(0)
            .max(u64::from(read_u32_le(image, self.optional + 60)?));
        (pointer != 0 && u64::try_from(pointer).ok()? == end && pointer <= image.len()).then_some(pointer)
    }

    /// File offset of data directory `index`'s [rva, size].
    pub fn directory_at(&self, index: usize) -> usize {
        self.optional + if self.pe32 { 96 } else { 112 } + index * 8
    }

    pub fn directory<const INDEX: usize>(&self, image: &[u8]) -> Option<(u32, u32)> {
        self.directory_in::<INDEX>(image)
    }

    /// [`Self::directory`] of an image that need not be in memory.
    pub fn directory_in<const INDEX: usize>(
        &self,
        image: &(impl bald_file_ranges::Ranges + ?Sized),
    ) -> Option<(u32, u32)> {
        let entry = image.array::<8>(self.directory_at(INDEX))?;
        Some((read_u32_le(&entry, 0)?, read_u32_le(&entry, 4)?))
    }

    pub fn size_of_image_at(&self) -> usize {
        self.optional + 56
    }

    /// The file offset of `rva`, within a section's raw data.
    pub fn file_offset(&self, rva: u64) -> Option<u64> {
        self.sections.iter().find_map(|s| {
            let start = u64::from(s.rva);
            (rva >= start && rva < start + u64::from(s.raw_size)).then(|| u64::from(s.raw_offset) + rva - start)
        })
    }
}
