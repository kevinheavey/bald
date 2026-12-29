//! Byte ranges of an image in memory or in an open file. A parser that needs
//! a few tables of a large file reads just those, without mapping it.
#![forbid(unsafe_code)]
use std::borrow::Cow;
use std::fs::File;
use std::io::{Read as _, Seek as _, SeekFrom};

pub trait Ranges {
    fn size(&self) -> usize;
    /// The `len` bytes at `at`, or `None` when they are not all there.
    fn range(&self, at: usize, len: usize) -> Option<Cow<'_, [u8]>>;

    fn array<const N: usize>(&self, at: usize) -> Option<[u8; N]> {
        self.range(at, N)?.as_ref().try_into().ok()
    }
}

impl Ranges for [u8] {
    fn size(&self) -> usize {
        self.len()
    }
    fn range(&self, at: usize, len: usize) -> Option<Cow<'_, [u8]>> {
        self.get(at..at.checked_add(len)?).map(Cow::Borrowed)
    }
}

/// An open file, whose size is taken once.
pub struct FileRanges {
    file: File,
    size: usize,
}

impl FileRanges {
    pub fn open(path: &std::path::Path) -> std::io::Result<Self> {
        Self::new(File::open(path)?)
    }
    /// Borrow the same handle for metadata checks across range reads.
    pub fn file(&self) -> &File {
        &self.file
    }
    /// The file's cursor moves with each read.
    pub fn new(file: File) -> std::io::Result<Self> {
        let size = usize::try_from(file.metadata()?.len()).map_err(std::io::Error::other)?;
        Ok(Self { file, size })
    }
}

impl Ranges for FileRanges {
    fn size(&self) -> usize {
        self.size
    }
    fn range(&self, at: usize, len: usize) -> Option<Cow<'_, [u8]>> {
        // Checked before allocating: a corrupt header can name any length.
        if at.checked_add(len)? > self.size {
            return None;
        }
        let mut file = &self.file;
        file.seek(SeekFrom::Start(at as u64)).ok()?;
        let mut bytes = Vec::with_capacity(len);
        file.take(len as u64).read_to_end(&mut bytes).ok()?;
        (bytes.len() == len).then_some(Cow::Owned(bytes))
    }
}

#[cfg(test)]
mod tests {
    use super::{FileRanges, Ranges};

    #[test]
    fn a_file_gives_the_same_ranges_as_its_bytes() {
        let bytes: Vec<u8> = (0..10_000u32).map(|i| ((i * 7) >> 3) as u8).collect();
        let mut file = tempfile::NamedTempFile::new().unwrap();
        std::io::Write::write_all(&mut file, &bytes).unwrap();
        let ranges = FileRanges::open(file.path()).unwrap();
        assert_eq!(ranges.size(), bytes.len());
        for (at, len) in [(9_000, 1_000), (0, 10_000), (3, 0), (10_000, 0), (9_999, 2), (10_001, 0), (usize::MAX, 2)] {
            assert_eq!(ranges.range(at, len), bytes[..].range(at, len), "{at} {len}");
        }
        assert_eq!(ranges.array::<4>(9_996), bytes[..].array(9_996));
        assert_eq!(ranges.array::<4>(9_997), None);
        // Shortened after opening: an error, not a short range.
        file.as_file().set_len(100).unwrap();
        assert_eq!(ranges.range(90, 20), None);
        assert_eq!(ranges.range(80, 20).as_deref(), Some(&bytes[80..100]));
    }
}
