//! A library link's inputs and output held in the caller's memory.
//!
//! An input here stands in for the file of the same name: the argument list
//! still names it, and format detection and the loader look here before they
//! open a path. The output has a name too, for diagnostics, but no file.
use memmap2::MmapMut;
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Named input files whose bytes the caller holds.
#[derive(Default)]
pub struct Inputs<'a> {
    files: FxHashMap<PathBuf, &'a [u8]>,
}

impl<'a> Inputs<'a> {
    /// Add an input. False if another one has this name already: which of
    /// the two an argument means could not be told.
    #[must_use]
    pub fn insert(&mut self, name: PathBuf, bytes: &'a [u8]) -> bool {
        self.files.insert(name, bytes).is_none()
    }

    pub fn get(&self, name: &Path) -> Option<&'a [u8]> {
        self.files.get(name).copied()
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }
}

/// A finished output image.
pub struct Image(MmapMut);

impl std::ops::Deref for Image {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}

/// Where the writer leaves an output that goes to memory.
#[derive(Default)]
pub struct Output(bald_par::Mutex<Option<Image>>);

impl Output {
    /// Zeroed private memory for an image of `len` bytes. Unlike an output
    /// file's mapping, its pages must never be discarded: they would read as
    /// zeros again.
    pub fn allocate(len: usize) -> std::io::Result<MmapMut> {
        let map = MmapMut::map_anon(len)?;
        #[cfg(target_os = "linux")]
        if len >= 2 << 20 {
            let _ = map.advise(memmap2::Advice::HugePage);
        }
        Ok(map)
    }

    /// Hand over the finished image, replacing that of an attempt the link
    /// has since retried.
    pub fn set(&self, map: MmapMut) {
        self.0.with(|image| *image = Some(Image(map)));
    }

    pub fn take(&self) -> Option<Image> {
        self.0.with(Option::take)
    }
}

/// What one link keeps in memory. Links with either part use no relink
/// cache, which could prove neither unchanged.
#[derive(Default)]
pub struct Link<'a> {
    pub inputs: Inputs<'a>,
    /// Set for a link that writes no output file.
    pub output: Option<Arc<Output>>,
}
