//! A link's PDB, begun at the first size hint and written at the end.
//!
//! Without hints, or off Windows, it is written as
//! `bald_output_io::write_pdb_artifact` writes it.

use anyhow::{Context as _, Result};
use bald_output_io::OutputTransaction;
use std::path::Path;

/// Smaller PDBs fault in in a few milliseconds: not worth the helpers.
#[cfg(windows)]
const EARLY_MIN: usize = 64 << 20;
/// Large pages a link may hold and still fault its PDB in ahead (see `hint`).
#[cfg(windows)]
const LARGE_PAGES_MAX_MIB: u64 = 16 << 10;

pub struct PdbOutput<'a> {
    path: &'a Path,
    transaction: &'a OutputTransaction,
    #[cfg(windows)]
    early: std::sync::Mutex<Option<Early>>,
    /// What the helpers faulted in, once `write` has stopped them.
    faulted: std::sync::atomic::AtomicUsize,
}

#[cfg(windows)]
enum Early {
    Mapped(crate::map::EarlyMap),
    Plain(std::fs::File),
    /// Creating the file failed: `write` reports it as it would have.
    Failed,
}

impl<'a> PdbOutput<'a> {
    pub fn new(path: &'a Path, transaction: &'a OutputTransaction) -> Self {
        Self {
            path,
            transaction,
            #[cfg(windows)]
            early: std::sync::Mutex::new(None),
            faulted: std::sync::atomic::AtomicUsize::new(0),
        }
    }

    /// The PDB will be at least `lower` bytes: create and map it now, and
    /// fault that much in on helper threads (see `crate::map`).
    pub fn hint(&self, lower: usize) {
        #[cfg(windows)]
        {
            // One helper faulted file pages in at 4.3 GiB/s, eight at 8.8,
            // more no faster; an explicit worker count bounds them.
            let helpers = bald_execution::helpers(8);
            // The helpers' pages come from the free memory large pages need.
            // Chromium's link, holding 40 GiB of them by its PDB, took 17%
            // longer with helpers: acquiring its large pages took 4.7-6.4 s
            // of its threads' time, not 1.1, and its PDB phases stalled for
            // seconds. Clang's, holding 4.6 GiB, took 7% less.
            let (large_mib, _, large_too_slow) = bald_alloc_pages::large_page_report();
            if helpers == 0 || lower < EARLY_MIN || large_too_slow || large_mib >= LARGE_PAGES_MAX_MIB {
                return;
            }
            let mut early = self.early.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
            let early = early.get_or_insert_with(|| self.begin());
            if let Early::Mapped(map) = early {
                // A failure only leaves the rest for `write` to map.
                let _ = map.grow(lower, helpers);
            }
        }
        #[cfg(not(windows))]
        let _ = lower;
    }

    #[cfg(windows)]
    fn begin(&self) -> Early {
        let Ok(file) = bald_output_io::create_artifact(self.path, self.transaction) else {
            return Early::Failed;
        };
        if !(bald_output_windows_map::image_mapping_supported()
            && bald_output_windows_map::local_mapping(&self.transaction.resolve(self.path), &file))
        {
            return Early::Plain(file);
        }
        crate::map::EarlyMap::new(file).map_or_else(Early::Plain, Early::Mapped)
    }

    /// Bytes faulted in ahead of the writer, for `--stats`.
    pub fn faulted(&self) -> usize {
        #[cfg(windows)]
        if let Some(Early::Mapped(map)) = &*self.early.lock().unwrap_or_else(std::sync::PoisonError::into_inner) {
            return map.faulted();
        }
        self.faulted.load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Write the PDB, now `size` bytes, through `populate`.
    pub fn write(&self, size: usize, populate: &mut dyn FnMut(&mut [u8]) -> Result<()>) -> Result<()> {
        let context = || format!("cannot create PDB file {}", self.path.display());
        #[cfg(windows)]
        {
            let early = self.early.lock().unwrap_or_else(std::sync::PoisonError::into_inner).take();
            let file = match early {
                None | Some(Early::Failed) => None,
                Some(Early::Plain(file)) => Some(file),
                Some(Early::Mapped(mut map)) => {
                    map.stop_helpers();
                    self.faulted.store(map.faulted(), std::sync::atomic::Ordering::Relaxed);
                    if let Some(bytes) = map.finish(size).with_context(context)? {
                        populate(bytes)?;
                        self.transaction.hold_mapping(Box::new(map));
                        return Ok(());
                    }
                    // Below what is mapped: unmapped, the file is cut to size.
                    Some(map.into_file())
                }
            };
            if let Some(file) = file {
                return bald_output_io::write_pdb_into(file, self.path, size, self.transaction, populate)
                    .with_context(context);
            }
        }
        bald_output_io::write_pdb_artifact(self.path, size, self.transaction, populate).with_context(context)
    }
}
