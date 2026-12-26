//! The bytes a PE image is built in: a heap buffer, or the output file's own
//! mapping, so the image is written where it is published rather than built
//! on the heap and copied out (where `mapping_pays`). On a 4-CPU GitHub
//! runner (Linux 7.0) filling a fresh 38 MB file through its mapping took
//! 14 ms, against 34 ms for filling zeroed heap pages and writing them out.

use rayon::prelude::*;
use std::ops::{Deref, DerefMut};

/// Whether building an image in its output file's mapping pays here: on
/// Linux from 6.16, whose ext4 maps file pages in large folios as XFS
/// already did. Before that, each 4 KiB page of a fresh mapping faults and
/// journals on its own: on Linux 6.8 a ripgrep MinGW link took 75 ms built
/// in its mapping against 54 ms built on the heap and written out (4 CPUs).
/// On a 6975P runner (Linux 7.0) it took 54.6 ms against 61.6 ms.
pub fn mapping_pays() -> bool {
    static PAYS: bald_par::Once<bool> = bald_par::Once::new();
    *PAYS.get_or_init(|| {
        cfg!(target_os = "linux")
            && std::fs::read_to_string("/proc/sys/kernel/osrelease").is_ok_and(|release| {
                let mut numbers = release.split(['.', '-']).map(|part| part.trim().parse::<u32>().unwrap_or(0));
                (numbers.next().unwrap_or(0), numbers.next().unwrap_or(0)) >= (6, 16)
            })
    })
}

/// Allocate the first `len` bytes of `file` at once. Each fault of a page
/// without a block takes a lock of the file to reserve one, for which 27
/// workers queued: with this and huge pages, faulting in Chromium's 459 MB
/// took 37 ms, not 72. A tmpfs would clear the pages here, one by one.
fn allocate(file: &std::fs::File, len: usize) {
    #[cfg(target_os = "linux")]
    if let Ok(len) = i64::try_from(len)
        && nix::sys::statfs::fstatfs(file).is_ok_and(|fs| fs.filesystem_type() != nix::sys::statfs::TMPFS_MAGIC)
    {
        let _ = nix::fcntl::fallocate(file, nix::fcntl::FallocateFlags::empty(), 0, len);
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (file, len);
}

/// Write `bytes` at `offset` of an image written before.
pub fn write_at(path: &std::path::Path, offset: u64, bytes: &[u8]) -> std::io::Result<()> {
    use std::io::{Seek as _, Write as _};
    let mut file = std::fs::OpenOptions::new().write(true).open(path)?;
    file.seek(std::io::SeekFrom::Start(offset))?;
    file.write_all(bytes)
}

/// A growable byte buffer with the operations the image writer uses.
pub struct ImageBuf {
    storage: Storage,
}

enum Storage {
    /// Heap bytes, and the output file they belong in when a mapped image
    /// outgrew its room.
    Heap(Vec<u8>, Option<std::fs::File>),
    /// A fresh file's mapping of `map.len()` bytes, of which `len` are the
    /// image; the rest is reserved room, never touched until the image grows.
    Mapped { map: memmap2::MmapMut, len: usize, file: std::fs::File },
    /// Memory mapped for this image alone, as large as its room.
    Sparse { map: memmap2::MmapMut, len: usize },
}

impl ImageBuf {
    pub fn heap(bytes: Vec<u8>) -> Self {
        ImageBuf { storage: Storage::Heap(bytes, None) }
    }

    /// `len` zero bytes in `file`, which must be fresh (empty), mapped with
    /// room to grow to `capacity`. None if it cannot be sized or mapped.
    pub fn mapped(file: std::fs::File, len: usize, capacity: usize) -> Option<Self> {
        let capacity = capacity.max(len).max(1);
        allocate(&file, len);
        file.set_len(u64::try_from(capacity).ok()?).ok()?;
        // SAFETY: the caller's fresh output file, which nothing else maps or
        // writes while the link builds its image.
        let map = unsafe { memmap2::MmapMut::map_mut(&file) }.ok()?;
        #[cfg(target_os = "linux")]
        let _ = map.advise(memmap2::Advice::HugePage);
        Some(ImageBuf { storage: Storage::Mapped { map, len, file } })
    }

    /// `len` zero bytes with room to grow to `capacity`, of which only the
    /// pages written to take memory. None if they cannot be mapped.
    pub fn sparse(len: usize, capacity: usize) -> Option<Self> {
        let map = memmap2::MmapMut::map_anon(capacity.max(len).max(1)).ok()?;
        Some(ImageBuf { storage: Storage::Sparse { map, len } })
    }

    pub fn len(&self) -> usize {
        match &self.storage {
            Storage::Heap(bytes, _) => bytes.len(),
            Storage::Mapped { len, .. } | Storage::Sparse { len, .. } => *len,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn truncate(&mut self, new_len: usize) {
        match &mut self.storage {
            Storage::Heap(bytes, _) => bytes.truncate(new_len),
            Storage::Mapped { len, .. } | Storage::Sparse { len, .. } => *len = (*len).min(new_len),
        }
    }

    /// Grow with `VALUE` bytes, or shrink, to `new_len`.
    pub fn resize<const VALUE: u8>(&mut self, new_len: usize) {
        let old = self.len();
        if new_len <= old {
            self.truncate(new_len);
            return;
        }
        self.grow_to(new_len);
        self[old..new_len].fill(VALUE);
    }

    pub fn extend_from_slice(&mut self, bytes: &[u8]) {
        let old = self.len();
        self.grow_to(old + bytes.len());
        self[old..].copy_from_slice(bytes);
    }

    /// `extend_from_slice` with the pool's threads: a C++ image's symbol and
    /// string tables can exceed 100 MB.
    pub fn extend_parallel(&mut self, par: &bald_par::Par, bytes: &[u8]) {
        const CHUNK: usize = 1 << 20;
        if let Storage::Heap(image, _) = &mut self.storage {
            image.reserve(bytes.len());
            let room = &mut image.spare_capacity_mut()[..bytes.len()];
            par.chunks_mut(room, CHUNK).zip(par.chunks(bytes, CHUNK)).for_each(|(to, from)| {
                to.write_copy_of_slice(from);
            });
            // SAFETY: the copies filled this much of the spare capacity.
            unsafe { image.set_len(image.len() + bytes.len()) };
            return;
        }
        let old = self.len();
        self.grow_to(old + bytes.len());
        let room = &mut self[old..];
        par.chunks_mut(room, CHUNK).zip(par.chunks(bytes, CHUNK)).for_each(|(to, from)| to.copy_from_slice(from));
    }

    /// Set the length to `new_len` (at least the current one) with
    /// unspecified new bytes, moving to the heap past the mapped room.
    fn grow_to(&mut self, new_len: usize) {
        match &mut self.storage {
            Storage::Heap(bytes, _) => bytes.resize(new_len, 0),
            Storage::Mapped { map, len, .. } | Storage::Sparse { map, len } if new_len <= map.len() => *len = new_len,
            Storage::Mapped { map, len, .. } | Storage::Sparse { map, len } => {
                let mut bytes = Vec::with_capacity(new_len);
                bytes.extend_from_slice(&map[..*len]);
                bytes.resize(new_len, 0);
                // The heap image is written over the file when published.
                let file = match &self.storage {
                    Storage::Mapped { file, .. } => file.try_clone().ok(),
                    Storage::Heap(..) | Storage::Sparse { .. } => None,
                };
                self.storage = Storage::Heap(bytes, file);
            }
        }
    }

    /// Publish the image in its file, made executable: a mapped image's file
    /// cut to the image's length (its view stays readable up to it), or a heap
    /// image written into `fallback` when mapping failed or a layout retry
    /// discarded the mapping. False when the caller still needs to write it.
    pub fn publish_to(&mut self, fallback: Option<&std::fs::File>) -> std::io::Result<bool> {
        use std::io::{Seek as _, Write as _};
        let len = u64::try_from(self.len()).map_err(std::io::Error::other)?;
        let already_in_file = self.is_mapped();
        #[cfg(windows)]
        if let Storage::Mapped { map, len, file } = &self.storage {
            if *len == map.len() {
                return Ok(true);
            }
            // Windows refuses to truncate a file with an open mapped section.
            // Retain the image bytes for the caller, then release the view.
            self.storage = Storage::Heap(map[..*len].to_vec(), Some(file.try_clone()?));
        }
        let bytes: &[u8] = self;
        let file = match &self.storage {
            Storage::Mapped { file, .. } => file,
            Storage::Heap(..) | Storage::Sparse { .. } => {
                let own = if let Storage::Heap(_, own) = &self.storage { own.as_ref() } else { None };
                let Some(mut file) = own.or(fallback) else { return Ok(false) };
                if !already_in_file {
                    file.rewind()?;
                    file.write_all(bytes)?;
                }
                file
            }
        };
        file.set_len(len)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            file.set_permissions(std::fs::Permissions::from_mode(bald_output_stage::output_mode(true)))?;
        }
        Ok(true)
    }

    /// Whether the image is the output file's mapping.
    pub fn is_mapped(&self) -> bool {
        matches!(self.storage, Storage::Mapped { .. })
    }
}

impl Deref for ImageBuf {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match &self.storage {
            Storage::Heap(bytes, _) => bytes,
            Storage::Mapped { map, len, .. } | Storage::Sparse { map, len } => &map[..*len],
        }
    }
}

impl DerefMut for ImageBuf {
    fn deref_mut(&mut self) -> &mut [u8] {
        match &mut self.storage {
            Storage::Heap(bytes, _) => bytes,
            Storage::Mapped { map, len, .. } | Storage::Sparse { map, len } => &mut map[..*len],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mapped_and_heap_buffers_agree() {
        let dir = std::env::temp_dir().join(format!("bald-pe-image-buf-{}", std::process::id()));
        let file = std::fs::OpenOptions::new().read(true).write(true).create(true).truncate(true).open(&dir).unwrap();
        let mut mapped = ImageBuf::mapped(file, 8, 64).unwrap();
        let mut heap = ImageBuf::heap(vec![0; 8]);
        let mut sparse = ImageBuf::sparse(8, 64).unwrap();
        for buf in [&mut mapped, &mut heap, &mut sparse] {
            buf[2] = 7;
            buf.extend_from_slice(b"abc");
            buf.truncate(9);
            buf.resize::<5>(12);
            bald_test_support_par::par(|par| buf.extend_parallel(par, &[1; 60]));
        }
        assert!(!mapped.is_mapped(), "growing past the room moves to the heap");
        assert!(mapped.publish_to(None).unwrap(), "and is written into its own file");
        assert_eq!(std::fs::read(&dir).unwrap(), &*heap);
        assert_eq!(&*mapped, &*heap);
        assert_eq!(&*sparse, &*heap);
        assert_eq!(mapped.len(), 72);
        let mut within = ImageBuf::mapped(std::fs::File::create(&dir).unwrap(), 4, 16);
        assert!(within.is_none(), "a write-only file cannot be mapped");
        let file = std::fs::OpenOptions::new().read(true).write(true).truncate(true).open(&dir).unwrap();
        within = ImageBuf::mapped(file, 4, 16);
        let mut within = within.unwrap();
        within.resize::<9>(10);
        assert!(within.is_mapped());
        assert_eq!(&within[..], &[0, 0, 0, 0, 9, 9, 9, 9, 9, 9]);
        assert!(within.publish_to(None).unwrap());
        assert!(!ImageBuf::heap(vec![1]).publish_to(None).unwrap());
        let file = std::fs::OpenOptions::new().read(true).write(true).open(&dir).unwrap();
        assert_eq!(file.metadata().unwrap().len(), 10);
        assert_eq!(within[9], 9);
        within[0] = 7;
        assert!(within.publish_to(None).unwrap());
        assert_eq!(std::fs::read(&dir).unwrap(), &*within);
        std::fs::remove_file(&dir).unwrap();
    }
}
