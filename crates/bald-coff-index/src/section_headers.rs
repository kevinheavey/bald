use bald_coff_types::SectionHeader;
use std::borrow::Cow;

/// An object's section headers: those in its file, unless one was changed.
/// Copies of Debug Clang's 12.7 million took 500 MB, most of them for
/// sections the link drops.
#[derive(Clone, Debug, Default)]
pub struct SectionHeaders<'a>(Cow<'a, [SectionHeader]>);

impl<'a> SectionHeaders<'a> {
    /// The `count` headers at `offset` of `data`.
    pub fn read(data: &'a [u8], offset: usize, count: usize) -> Option<Self> {
        let size = size_of::<SectionHeader>();
        let bytes = bald_binary_read::slice(data, offset, count.checked_mul(size)?)?;
        // An object at an odd address, which no archive has.
        let copy = || bytes.chunks_exact(size).map(bytemuck::pod_read_unaligned).collect();
        Some(Self(bytemuck::try_cast_slice(bytes).map_or_else(|_| Cow::Owned(copy()), Cow::Borrowed)))
    }
    /// Whether they are the file's own, none changed.
    pub fn as_read(&self) -> bool {
        matches!(self.0, Cow::Borrowed(_))
    }
    pub fn push(&mut self, header: SectionHeader) {
        self.0.to_mut().push(header);
    }
}

impl std::ops::Deref for SectionHeaders<'_> {
    type Target = [SectionHeader];
    #[inline]
    fn deref(&self) -> &[SectionHeader] {
        &self.0
    }
}
impl std::ops::DerefMut for SectionHeaders<'_> {
    fn deref_mut(&mut self) -> &mut [SectionHeader] {
        self.0.to_mut()
    }
}
impl From<Vec<SectionHeader>> for SectionHeaders<'_> {
    fn from(headers: Vec<SectionHeader>) -> Self {
        Self(Cow::Owned(headers))
    }
}
impl<'s> IntoIterator for &'s SectionHeaders<'_> {
    type Item = &'s SectionHeader;
    type IntoIter = std::slice::Iter<'s, SectionHeader>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<'s> IntoIterator for &'s mut SectionHeaders<'_> {
    type Item = &'s mut SectionHeader;
    type IntoIter = std::slice::IterMut<'s, SectionHeader>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

#[cfg(test)]
mod tests {
    use super::SectionHeaders;

    #[test]
    fn headers_read_the_same_at_any_address_and_change_only_in_a_copy() {
        let mut bytes = vec![0u8; 4 + 2 * 40];
        for (at, byte) in bytes.iter_mut().enumerate() {
            *byte = at as u8;
        }
        for offset in 0..4 {
            let mut headers = SectionHeaders::read(&bytes, offset, 2).unwrap();
            assert_eq!(headers.len(), 2);
            for (index, header) in headers.iter().enumerate() {
                let start = offset + index * 40;
                assert_eq!(header.name, bytes[start..start + 8]);
                let size = header.size_of_raw_data;
                assert_eq!(size.to_le_bytes(), bytes[start + 16..start + 20]);
            }
            headers[1].size_of_raw_data = 7;
            headers.push(headers[0]);
            let sizes: Vec<u32> = headers.iter().map(|header| header.size_of_raw_data).collect();
            assert_eq!((sizes[1], sizes[2], sizes.len()), (7, sizes[0], 3));
        }
        assert!(SectionHeaders::read(&bytes, 5, 2).is_none());
        assert!(SectionHeaders::read(&bytes, 0, usize::MAX).is_none());
    }
}
