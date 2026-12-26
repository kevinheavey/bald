//! An archive whose large members are read only as it is written.
use bald_output_prepopulate::artifact::Contents;
use std::fs::File;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// A member's contents.
pub enum Source {
    Bytes(Vec<u8>),
    File { path: PathBuf, size: usize },
}

/// Whether a file gives its bytes to one reader only.
pub fn is_fifo(metadata: &std::fs::Metadata) -> bool {
    #[cfg(unix)]
    let fifo = std::os::unix::fs::FileTypeExt::is_fifo(&metadata.file_type());
    #[cfg(not(unix))]
    let fifo = {
        let _ = metadata;
        false
    };
    fifo
}

impl Source {
    /// A regular file is opened now, to find out whether it can be, and read
    /// later. The size of anything else says nothing: read it now. A FIFO
    /// that the link has read would wait for another writer.
    pub fn open(path: PathBuf) -> io::Result<Self> {
        const SMALL: u64 = 16 << 10;
        let metadata = std::fs::metadata(&path)?;
        if is_fifo(&metadata) {
            return Err(io::Error::other("a FIFO can be read only once"));
        }
        match usize::try_from(metadata.len()) {
            Ok(size) if metadata.is_file() && metadata.len() >= SMALL => {
                File::open(&path)?;
                Ok(Self::File { path, size })
            }
            _ => std::fs::read(&path).map(Self::Bytes),
        }
    }

    pub fn size(&self) -> usize {
        match self {
            Self::Bytes(bytes) => bytes.len(),
            Self::File { size, .. } => *size,
        }
    }

    fn read(&self, offset: usize, to: &mut [u8]) -> io::Result<()> {
        match self {
            Self::Bytes(bytes) => to.copy_from_slice(&bytes[offset..offset + to.len()]),
            Self::File { path, .. } => {
                let file = File::open(path)?;
                #[cfg(unix)]
                std::os::unix::fs::FileExt::read_exact_at(&file, to, offset as u64)?;
                #[cfg(not(unix))]
                {
                    use std::io::{Read as _, Seek as _};
                    let mut file = file;
                    file.seek(io::SeekFrom::Start(offset as u64))?;
                    file.read_exact(to)?;
                }
            }
        }
        Ok(())
    }
}

/// Headers and members in turn, each member with the name to report it by.
#[derive(Default)]
pub struct Archive {
    parts: Vec<(usize, Arc<Source>, PathBuf)>,
    size: usize,
    unreadable: bald_par::Mutex<Vec<(PathBuf, io::Error)>>,
}

impl Archive {
    fn add(&mut self, source: Arc<Source>, name: PathBuf) {
        let start = self.size;
        self.size += source.size();
        self.parts.push((start, source, name));
    }

    pub fn push(&mut self, header: Vec<u8>, name: &Path, member: Arc<Source>) {
        self.finish(header);
        self.add(member, name.to_owned());
    }

    pub fn finish(&mut self, bytes: Vec<u8>) {
        self.add(Arc::new(Source::Bytes(bytes)), PathBuf::new());
    }

    /// Members that could be opened but not read to their end, once each.
    /// The archive has zeros for what is missing.
    pub fn into_unreadable(self) -> Vec<(PathBuf, io::Error)> {
        let mut unreadable = self.unreadable.into_inner();
        unreadable.sort_by(|a, b| a.0.cmp(&b.0));
        unreadable.dedup_by(|a, b| a.0 == b.0);
        unreadable
    }
}

impl Contents for Archive {
    fn size(&self) -> usize {
        self.size
    }

    fn fill(&self, offset: usize, mut to: &mut [u8]) {
        let first = self.parts.partition_point(|part| part.0 <= offset).saturating_sub(1);
        let mut at = offset;
        for (start, source, name) in &self.parts[first..] {
            if to.is_empty() {
                return;
            }
            let skip = at - start;
            let count = to.len().min(source.size().saturating_sub(skip));
            let (part, rest) = to.split_at_mut(count);
            if let Err(error) = source.read(skip, part) {
                part.fill(0);
                self.unreadable.with(|unreadable| unreadable.push((name.clone(), error)));
            }
            to = rest;
            at += count;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn any_range_reads_across_members_and_reports_a_shrunken_file_once() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("large");
        let body: Vec<u8> = (0..50_000).map(|i| (i % 251) as u8).collect();
        std::fs::write(&path, &body).unwrap();
        let mut archive = Archive::default();
        let source = Arc::new(Source::open(path.clone()).unwrap());
        assert!(matches!(*source, Source::File { .. }));
        archive.push(b"one".to_vec(), &path, source.clone());
        archive.push(Vec::new(), Path::new("empty"), Arc::new(Source::Bytes(Vec::new())));
        archive.push(b"two".to_vec(), &path, source);
        archive.finish(b"end".to_vec());
        let whole = [b"one", &body[..], b"two", &body, b"end"].concat();
        assert_eq!(archive.size(), whole.len());
        for (from, to) in [(0, whole.len()), (2, 4), (3, 3), (49_990, 50_020), (50_003, 50_006), (100_006, 100_009)] {
            let mut bytes = vec![0xee; to - from];
            archive.fill(from, &mut bytes);
            assert!(bytes == whole[from..to], "{from}..{to}");
        }
        std::fs::write(&path, b"short").unwrap();
        let mut bytes = vec![0xee; whole.len()];
        archive.fill(0, &mut bytes);
        assert_eq!((&bytes[..3], &bytes[whole.len() - 3..]), (&b"one"[..], &b"end"[..]));
        let unreadable = archive.into_unreadable();
        assert_eq!(unreadable.len(), 1);
        assert_eq!(unreadable[0].0, path);
    }
}
