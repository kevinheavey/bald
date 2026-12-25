//! The output file of a Mach-O link, written while the link still runs.
//!
//! Linux gives a file its pages one thread at a time, at 1.5 GB/s on ext4
//! (6.8), so writing Clang's 107 MB at the end took 60 of the link's 270 ms.
//! The file of a large image is mapped early instead: helper threads take its
//! pages while the inputs are resolved, and the image is built in them.
use std::fs::File;
use std::ops::{Deref, DerefMut, Range};

/// The bytes of an image under construction.
pub enum ImageBytes {
    Heap(Vec<u8>),
    /// The output file's own.
    #[cfg(target_os = "linux")]
    Mapped(bald_output_growing_map::Lent),
}

impl Deref for ImageBytes {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            Self::Heap(bytes) => bytes,
            #[cfg(target_os = "linux")]
            Self::Mapped(bytes) => bytes,
        }
    }
}

impl DerefMut for ImageBytes {
    fn deref_mut(&mut self) -> &mut [u8] {
        match self {
            Self::Heap(bytes) => bytes,
            #[cfg(target_os = "linux")]
            Self::Mapped(bytes) => bytes,
        }
    }
}

impl ImageBytes {
    /// Whether the output file has what is written here.
    pub fn in_file(&self) -> bool {
        !matches!(self, Self::Heap(_))
    }
}

/// Where a part of the file that follows the image is written.
pub enum Part<'f> {
    File(&'f File),
    /// The part's own bytes, still zeros.
    #[cfg(target_os = "linux")]
    Mapped(bald_output_growing_map::Lent),
}

/// The opened output, empty but for at most its first byte.
pub struct EarlyOutput<'f> {
    file: &'f File,
    #[cfg(target_os = "linux")]
    map: bald_par::Mutex<Mapping>,
}

#[cfg(target_os = "linux")]
#[derive(Default)]
struct Mapping {
    map: Option<bald_output_growing_map::EarlyMap>,
    /// Mapping was tried, or the image went to the heap.
    settled: bool,
}

/// A smaller file is written about as fast at the end.
#[cfg(target_os = "linux")]
const LEAST: usize = 16 << 20;

impl<'f> EarlyOutput<'f> {
    pub fn new(file: &'f File) -> Self {
        Self {
            file,
            #[cfg(target_os = "linux")]
            map: Default::default(),
        }
    }

    pub fn file(&self) -> &'f File {
        self.file
    }

    /// The file will hold about `size` bytes or more: get their pages.
    pub fn expect(&self, size: u64) {
        #[cfg(target_os = "linux")]
        {
            let helpers = bald_execution::helpers(4);
            let size = usize::try_from(size).unwrap_or(usize::MAX);
            if helpers == 0 || size < LEAST || bald_execution::embedded() {
                return;
            }
            self.map.with(|mapping| {
                if !std::mem::replace(&mut mapping.settled, true) && has_room(self.file, size) {
                    mapping.map =
                        (self.file.try_clone().ok()).and_then(|file| bald_output_growing_map::EarlyMap::new(file).ok());
                }
                if let Some(map) = &mut mapping.map {
                    // The image faults in what the helpers did not reach.
                    let _ = map.grow(size, helpers);
                }
            });
        }
        #[cfg(not(target_os = "linux"))]
        let _ = size;
    }

    /// `len` zeros for the image, which the file starts with.
    pub fn image(&self, len: usize) -> ImageBytes {
        #[cfg(target_os = "linux")]
        if let Some(lent) = self.lend(0..len) {
            return ImageBytes::Mapped(lent);
        }
        ImageBytes::Heap(vec![0; len])
    }

    /// Where to write the file's `range`, which lies past the image and every
    /// range asked for before.
    pub fn part(&self, range: Range<usize>) -> Part<'f> {
        #[cfg(target_os = "linux")]
        if let Some(lent) = self.lend(range) {
            return Part::Mapped(lent);
        }
        #[cfg(not(target_os = "linux"))]
        let _ = range;
        Part::File(self.file)
    }

    #[cfg(target_os = "linux")]
    fn lend(&self, range: Range<usize>) -> Option<bald_output_growing_map::Lent> {
        self.map.with(|mapping| {
            mapping.settled = true;
            mapping.map.as_mut()?.lend(range).ok()?
        })
    }

    /// The mapping, which takes long to undo: a link can return first.
    pub fn unmap_later(&self) -> impl Send + 'static {
        #[cfg(target_os = "linux")]
        return self.map.with(|mapping| mapping.map.take());
        #[cfg(not(target_os = "linux"))]
        ()
    }

    /// Give a mapped file, whose image is in place, its `size`. `holes`, zeros
    /// in the image, take no disk blocks.
    pub fn seal(&self, size: usize, holes: &[Range<u64>]) -> std::io::Result<()> {
        #[cfg(target_os = "linux")]
        self.map.with(|mapping| -> std::io::Result<()> {
            let Some(map) = &mut mapping.map else { return Ok(()) };
            map.seal(size)?;
            for hole in holes {
                use rustix::fs::{FallocateFlags, fallocate};
                // It only saves space, where the file system can.
                let flags = FallocateFlags::PUNCH_HOLE | FallocateFlags::KEEP_SIZE;
                let _ = fallocate(self.file, flags, hole.start, hole.end - hole.start);
            }
            Ok(())
        })?;
        let _ = (size, holes);
        Ok(())
    }
}

/// A page that finds no disk block kills the process, so stay far from it.
#[cfg(target_os = "linux")]
fn has_room(file: &File, size: usize) -> bool {
    rustix::fs::fstatvfs(file).is_ok_and(|stat| stat.f_bavail.saturating_mul(stat.f_frsize) / 8 >= size as u64)
}
