//! A link's PDB, begun at the first size hint and written at the end.
//!
//! Without hints, or on other systems than Windows and Linux, it is written
//! as `bald_output_io::write_pdb_artifact` writes it.

use anyhow::{Context as _, Result};
use bald_output_io::OutputTransaction;
use bald_pdb_model::OutputStream;
#[cfg(target_os = "linux")]
use rayon::prelude::*;
use std::path::Path;

/// Smaller PDBs fault in in a few milliseconds: not worth the helpers.
#[cfg(any(windows, target_os = "linux"))]
const EARLY_MIN: usize = 64 << 20;
/// What a stream's thread has left at the end that all threads then copy.
#[cfg(target_os = "linux")]
const COPIED_MIN: usize = 16 << 20;
/// With large pages, free memory the helpers leave for them beyond half of
/// what the link holds (see `hint`).
#[cfg(windows)]
const LARGE_RESERVE: usize = 4 << 30;

pub struct PdbOutput<'a> {
    path: &'a Path,
    transaction: &'a OutputTransaction,
    #[cfg(any(windows, target_os = "linux"))]
    early: bald_par::Mutex<Option<Early>>,
    /// What the helpers faulted in, once `write` has stopped them.
    faulted: std::sync::atomic::AtomicUsize,
}

#[cfg(windows)]
use crate::map::EarlyMap;
#[cfg(target_os = "linux")]
use bald_output_growing_map::EarlyMap;

#[cfg(any(windows, target_os = "linux"))]
enum Early {
    Mapped(EarlyMap),
    Plain(std::fs::File),
    /// A thread writes to it (see `crate::stream`): a hint changes nothing.
    /// Mapped first, as `write` needs that and cannot do without it then.
    #[cfg(target_os = "linux")]
    Streaming(EarlyMap, std::sync::Arc<crate::stream::FileStream>),
    /// Creating the file failed: `write` reports it as it would have.
    Failed,
}

impl<'a> PdbOutput<'a> {
    pub fn new(path: &'a Path, transaction: &'a OutputTransaction) -> Self {
        Self {
            path,
            transaction,
            #[cfg(any(windows, target_os = "linux"))]
            early: bald_par::Mutex::new(None),
            faulted: std::sync::atomic::AtomicUsize::new(0),
        }
    }

    /// The PDB will be at least `lower` bytes: create and map it now, and
    /// fault that much in on helper threads (see `crate::map`).
    pub fn hint(&self, par: &bald_par::Par, lower: usize) {
        #[cfg(windows)]
        {
            // One helper faulted file pages in at 4.3 GiB/s, eight at 8.8,
            // more no faster; an explicit worker count bounds them.
            let helpers = bald_execution::helpers(8);
            let (large_mib, _, large_too_slow) = bald_alloc_pages::large_page_report();
            if helpers == 0 || lower < EARLY_MIN {
                return;
            }
            // The helpers' pages come from the free (zeroed and free-list)
            // memory large pages need. Chromium's link holds 34 GiB of them
            // at its first hint, 11.5 GiB free, and took 8 GiB more: faulting
            // its whole 5 GiB PDB in made the link 17% slower, acquiring its
            // large pages taking 4.7-6.4 s of its threads' time, not 1.1, and
            // its PDB phases stalling for seconds; 2.3 GiB of it, still 5.1 s.
            // Links took up to 23% more large pages after their first hint;
            // half of what they hold, and LARGE_RESERVE, stay free. Chromium's
            // then faults nothing in; Clang's (4.3 GiB of large pages, 34 GiB
            // free), Blender's and O3DE's fault their PDBs in whole, 3-5% faster.
            // Once acquisition is judged too slow the link takes no more large
            // pages (a page cache of standby pages leaves too few free ones),
            // so nothing else waits for the free memory the helpers use.
            let room = if large_mib == 0 || large_too_slow {
                usize::MAX
            } else {
                // Half of `large_mib` MiB, in bytes.
                let reserve = (large_mib as usize) << 19;
                free_memory().map_or(0, |free| free.saturating_sub(reserve + LARGE_RESERVE))
            };
            let begun = self.early.with(|early| (early.is_some() || room >= EARLY_MIN).then_some(early.is_some()));
            match begun {
                None => return,
                // Created outside the lock: the transaction's artifact check
                // may read inputs in parallel. A racing hint's create fails
                // (the path is already tracked) and yields to the one that
                // made the file.
                Some(false) => {
                    let fresh = self.begin(par);
                    let unused = self.early.with(|early| match early {
                        None | Some(Early::Failed) => early.replace(fresh),
                        Some(_) => Some(fresh),
                    });
                    drop(unused);
                }
                Some(true) => {}
            }
            self.early.with(|early| {
                if let Some(Early::Mapped(map)) = early {
                    // Pages mapped but not yet faulted in will still take from
                    // the free memory `room` counts. A failure only leaves the
                    // rest for `write` to map.
                    let _ = map.grow(lower.min(map.faulted().saturating_add(room)), helpers);
                }
            });
        }
        #[cfg(target_os = "linux")]
        {
            // Beside the link's workers, on CPUs those leave idle: more
            // helpers contend for the file's page-cache lock.
            let idle = bald_execution::allowed_cpus().saturating_sub(rayon::current_num_threads());
            let helpers = bald_execution::helpers(4).min(idle / 2);
            if helpers == 0 || lower < EARLY_MIN {
                return;
            }
            if self.early.with(|early| early.is_none()) {
                // Created outside the lock, as below.
                let fresh = match bald_output_io::create_artifact(par, self.path, self.transaction) {
                    Ok(file) => EarlyMap::new(file).map_or_else(Early::Plain, Early::Mapped),
                    Err(_) => Early::Failed,
                };
                let unused = self.early.with(|early| match early {
                    None | Some(Early::Failed) => early.replace(fresh),
                    Some(_) => Some(fresh),
                });
                drop(unused);
            }
            self.early.with(|early| {
                if let Some(Early::Mapped(map)) = early {
                    // A failure only leaves the rest for `write` to fault in.
                    let _ = map.grow(lower, helpers);
                }
            });
        }
        #[cfg(not(any(windows, target_os = "linux")))]
        let _ = (par, lower);
    }

    /// Run `run` once, with the PDB's file for it to give streams to, which
    /// `write` finds there; or with nothing where the file takes none before
    /// the PDB is complete. The PDB is no larger than `size`.
    pub fn stream(&self, par: &bald_par::Par, size: usize, run: &mut dyn FnMut(Option<&dyn OutputStream>)) {
        #[cfg(target_os = "linux")]
        if let Some(stream) = self.begin_stream(par, size) {
            return run(Some(&*stream));
        }
        #[cfg(not(target_os = "linux"))]
        let _ = (par, size);
        run(None);
    }

    #[cfg(target_os = "linux")]
    fn begin_stream(&self, par: &bald_par::Par, size: usize) -> Option<std::sync::Arc<crate::stream::FileStream>> {
        let begun = self.early.with(|early| match early {
            None => Ok(()),
            Some(Early::Streaming(_, stream)) => Err(Some(stream.clone())),
            Some(_) => Err(None),
        });
        if let Err(begun) = begun {
            return begun;
        }
        // Past the process's limit, writing to the file would end it.
        let limit = rustix::process::getrlimit(rustix::process::Resource::Fsize).current;
        if bald_execution::embedded() || limit.is_some_and(|limit| limit < size as u64) {
            return None;
        }
        // Created outside the lock, as for a hint.
        let Ok(file) = bald_output_io::create_artifact(par, self.path, self.transaction) else {
            self.early.with(|early| *early = Some(Early::Failed));
            return None;
        };
        let (early, stream) = match EarlyMap::new(file) {
            Ok(map) => match map.file().try_clone().ok().and_then(crate::stream::FileStream::new) {
                Some(stream) => {
                    let stream = std::sync::Arc::new(stream);
                    (Early::Streaming(map, stream.clone()), Some(stream))
                }
                None => (Early::Mapped(map), None),
            },
            // No regular file, a file system without mappings, or too little
            // address space.
            Err(file) => (Early::Plain(file), None),
        };
        self.early.with(|slot| *slot = Some(early));
        stream
    }

    #[cfg(windows)]
    fn begin(&self, par: &bald_par::Par) -> Early {
        let Ok(file) = bald_output_io::create_artifact(par, self.path, self.transaction) else {
            return Early::Failed;
        };
        if !(bald_output_windows_map::image_mapping_supported()
            && bald_output_windows_map::local_mapping(&self.transaction.resolve(self.path), &file))
        {
            return Early::Plain(file);
        }
        EarlyMap::new(file).map_or_else(Early::Plain, Early::Mapped)
    }

    /// Bytes faulted in ahead of the writer, for `--stats`.
    pub fn faulted(&self) -> usize {
        #[cfg(any(windows, target_os = "linux"))]
        if let Some(faulted) = self.early.with(|early| match early {
            Some(Early::Mapped(map)) => Some(map.faulted()),
            _ => None,
        }) {
            return faulted;
        }
        self.faulted.load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Write the PDB, now `size` bytes, through `populate`.
    pub fn write(
        &self,
        par: &bald_par::Par,
        size: usize,
        populate: &mut dyn FnMut(&mut [u8]) -> Result<()>,
    ) -> Result<()> {
        let context = || format!("cannot create PDB file {}", self.path.display());
        #[cfg(any(windows, target_os = "linux"))]
        {
            let early = self.early.with(Option::take);
            let file = match early {
                None | Some(Early::Failed) => None,
                #[cfg(target_os = "linux")]
                Some(Early::Streaming(mut map, stream)) => {
                    let stream = std::sync::Arc::into_inner(stream).expect("streams end before the PDB is written");
                    let failed = || format!("cannot write PDB {}", self.path.display());
                    // One thread writes; the rest have nothing else to do now.
                    let most = if rayon::current_num_threads() >= 4 && bald_large_folio_output::large_folios(map.file())
                    {
                        COPIED_MIN
                    } else {
                        usize::MAX
                    };
                    let mut left = stream.finish(most).with_context(failed)?;
                    if !left.is_empty() && crate::stream::allocate(map.file(), &left, size).is_err() {
                        // Which reports a full file system.
                        crate::stream::write(map.file(), std::mem::take(&mut left)).with_context(failed)?;
                    }
                    let bytes = map.finish(size).with_context(failed)?.with_context(failed)?;
                    if !left.is_empty() {
                        crate::stream::copy(par, &left, bytes);
                        par.into_iter(left).for_each(drop);
                    }
                    populate(bytes)?;
                    self.transaction.hold_mapping(Box::new(map));
                    return Ok(());
                }
                Some(Early::Plain(file)) => Some(file),
                Some(Early::Mapped(mut map)) => {
                    map.stop_helpers();
                    self.faulted.store(map.faulted(), std::sync::atomic::Ordering::Relaxed);
                    if let Some(bytes) = map.finish(size).with_context(context)? {
                        populate(bytes)?;
                        #[cfg(windows)]
                        {
                            let (views, file) = map.into_parts();
                            self.transaction.hold_written_view(file, views);
                        }
                        #[cfg(not(windows))]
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
        bald_output_io::write_pdb_artifact(par, self.path, size, self.transaction, populate).with_context(context)
    }
}

/// Bytes on the zeroed and free page lists, which fresh pages, large ones
/// included, come from (the standby list must first be repurposed). An
/// undocumented query RAMMap makes too; it needs no privilege, and took
/// under a microsecond here.
#[cfg(windows)]
fn free_memory() -> Option<usize> {
    use windows_sys::Wdk::System::SystemInformation::NtQuerySystemInformation;
    /// SystemMemoryListInformation, and the start of what it fills.
    const MEMORY_LISTS: i32 = 80;
    #[repr(C)]
    struct MemoryLists {
        zero_pages: usize,
        free_pages: usize,
        /// Modified, modified-no-write and bad pages; standby and
        /// repurposed pages by priority; modified pages for the page file.
        rest: [usize; 20],
    }
    let mut lists = MemoryLists { zero_pages: 0, free_pages: 0, rest: [0; 20] };
    let mut written = 0;
    // SAFETY: fills a local record of the size passed.
    let status = unsafe {
        NtQuerySystemInformation(
            MEMORY_LISTS,
            (&raw mut lists).cast(),
            std::mem::size_of::<MemoryLists>() as u32,
            &mut written,
        )
    };
    // Page-list counts are of 4 KiB pages.
    (status == 0).then(|| (lists.zero_pages + lists.free_pages).saturating_mul(4096))
}
