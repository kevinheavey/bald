//! Write `--separate-debug-file`'s sections straight into the debug file.
//!
//! The link writes one image through one mapping. What no program loads, the
//! debug sections and the symbol table, follows the loaded contents: back
//! that part of the mapping with the debug file, at the offsets the split
//! gives those sections there (`block_shift`), and the split only has to add
//! what differs. Writing them to the program first meant a gigabyte copied
//! and then dropped from the page cache again for a large debug link.
use anyhow::Result;
use bald_elf_types::{SHF_ALLOC, SHT_NOTE};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_output_debug_split_contents::{block_shift, plan};
use bald_output_io::OutputTransaction;
use memmap2::MmapMut;
use std::fs::File;
use std::path::Path;

/// A multiple of every page size that Linux maps files with, and a divisor of
/// what `block_shift` moves by.
const PAGES: u64 = 64 << 10;

/// The debug file that a link can write as it writes the program: nothing
/// else rewrites the finished image.
pub fn while_writing(elf: &bald_args_elf::ElfArgs) -> Option<&std::path::Path> {
    elf.diagnostics.separate_debug_file.as_deref().filter(|_| {
        !elf.output_kind.is_relocatable() && !elf.diagnostics.debug_names && elf.optimization.oformat.is_none()
    })
}

/// The debug file a link will split off, and once its image has a layout
/// that allows it, that file as the end of the image's mapping.
pub struct Request<'a> {
    path: &'a Path,
    tail: bald_par::Once<Tail>,
}

/// The debug file behind an image's bytes from `at`, each `shift` lower.
pub struct Tail {
    file: File,
    at: u64,
    shift: u64,
}

/// What the image will look like.
pub struct Shape<'a> {
    pub outsecs: &'a [OutputSection],
    pub order: &'a [OutputSectionId],
    /// The end of the ELF and program headers.
    pub headers_end: u64,
    /// The offsets and sizes of the tables after the sections.
    pub tables: [(u64, u64); 2],
    pub total_size: u64,
}

impl Shape<'_> {
    /// Where the unloaded sections begin and how far they will move. The
    /// split computes the move again from the finished image: should the two
    /// ever differ, it stores what is not in its place.
    fn block(&self) -> Option<(u64, u64)> {
        let stored = || (self.order.iter()).map(|&id| &self.outsecs[id]).filter(|section| !section.is_nobits());
        let range = |section: &OutputSection| section.offset.get()..section.offset.get().saturating_add(section.size);
        let loaded = || stored().filter(|section| section.flags & SHF_ALLOC != 0);
        let mut head = self.headers_end;
        let notes = loaded().filter(|section| section.sh_type == SHT_NOTE).map(range).collect();
        let moved = plan(&mut head, notes);
        let head = moved.last().map_or(head, |run| run.old.end - run.shift);
        let loaded_end = loaded().map(|section| range(section).end).fold(self.headers_end, u64::max);
        let unloaded = || {
            (stored().filter(|section| section.flags & SHF_ALLOC == 0))
                .map(|section| (section.offset.get(), section.size, section.align))
                .chain(self.tables.map(|(offset, size)| (offset, size, 8)))
                .filter(|section| section.1 != 0)
        };
        let shift = block_shift(head, loaded_end, unloaded())?;
        Some((unloaded().next()?.0, shift))
    }
}

impl<'a> Request<'a> {
    pub fn new(path: &'a Path) -> Self {
        Self { path, tail: bald_par::Once::new() }
    }

    pub fn tail(&self) -> Option<&Tail> {
        self.tail.get()
    }

    /// Create the debug file, when it can hold the end of this image.
    pub fn open(
        &self,
        par: &bald_par::Par,
        transaction: &OutputTransaction,
        shape: &Shape<'_>,
    ) -> Result<Option<&Tail>> {
        if !cfg!(target_os = "linux")
            || bald_execution::embedded()
            || rayon::current_num_threads() == 1
            || transaction.staging().prefers_fresh_sparse()
            || self.path.as_os_str() == "-"
            || bald_special_output::is_special(self.path)
        {
            return Ok(None);
        }
        let Some((start, shift)) = shape.block() else { return Ok(None) };
        let at = start.next_multiple_of(PAGES);
        let file = bald_output_io::create_artifact(par, self.path, transaction)?;
        let len = shape.total_size - shift;
        file.set_len(len)?;
        reserve(&file, at - shift, shape.total_size - at)?;
        self.tail
            .set(Tail { file, at, shift })
            .map_err(|_| bald_error::implementation::literal("the debug file is already open"))?;
        Ok(self.tail())
    }
}

impl Tail {
    /// The end of the part of the image that stays in its own file.
    pub fn at(&self) -> u64 {
        self.at
    }

    /// Put the debug file behind the end of `map`, a mapping of the image's
    /// first `len` bytes at least.
    pub fn overlay(&self, map: &mut MmapMut, len: usize) -> Result<()> {
        #[cfg(target_os = "linux")]
        {
            use anyhow::Context as _;
            use bald_error::implementation::integer_context as int_context;
            use std::os::fd::AsRawFd as _;
            let at = usize::try_from(self.at).map_err(|e| int_context(e, "output file exceeds address space"))?;
            let offset = libc::off_t::try_from(self.at - self.shift).context("debug file offset overflows")?;
            anyhow::ensure!(at < len && len <= map.len(), "the debug file starts past the output mapping");
            // SAFETY: the pages replaced lie inside a mapping this borrow
            // owns, and the file is long enough for all of them. The mapping
            // still unmaps its whole range when dropped.
            let mapped = unsafe {
                libc::mmap(
                    map.as_mut_ptr().add(at).cast(),
                    len - at,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_SHARED | libc::MAP_FIXED,
                    self.file.as_raw_fd(),
                    offset,
                )
            };
            if mapped == libc::MAP_FAILED {
                return Err(anyhow::Error::new(std::io::Error::last_os_error()).context("cannot map the debug file"));
            }
        }
        #[cfg(not(target_os = "linux"))]
        let _ = (map, len);
        Ok(())
    }

    /// The bytes of `part` that lie in the program's pages of the image
    /// `view`, if it was borrowed from there. A section can start in them and
    /// end in the debug file.
    fn before(&self, view: &[u8], part: &[u8]) -> usize {
        let from = (part.as_ptr() as usize).wrapping_sub(view.as_ptr() as usize);
        if from < view.len() { (self.at as usize).saturating_sub(from).min(part.len()) } else { 0 }
    }

    /// Whether `part` of the image, wanted at `offset` in the debug file, is
    /// the very bytes that are there.
    fn holds(&self, view: &[u8], offset: u64, part: &[u8]) -> bool {
        let from = (part.as_ptr() as usize).wrapping_sub(view.as_ptr() as usize);
        from < view.len() && from as u64 >= self.at && from as u64 - self.shift == offset
    }

    /// Finish the debug file from its parts in file order.
    pub fn finish<'p>(
        &self,
        par: &bald_par::Par,
        view: &[u8],
        parts: impl Iterator<Item = (u64, &'p [u8])>,
    ) -> std::io::Result<()> {
        let mut end = 0;
        for (offset, part) in parts {
            end = offset + part.len() as u64;
            let (before, rest) = part.split_at(self.before(view, part));
            store(par, &self.file, offset, before)?;
            let offset = offset + before.len() as u64;
            if !self.holds(view, offset, rest) {
                store(par, &self.file, offset, rest)?;
            }
        }
        self.file.set_len(end)
    }

    /// Finish the program from its parts in file order. The debug file must
    /// be finished: this overwrites the unloaded bytes in the last pages of
    /// the image that are the program's own.
    pub fn finish_program<'p>(
        &self,
        par: &bald_par::Par,
        file: &File,
        view: &[u8],
        parts: impl Iterator<Item = (u64, &'p [u8])>,
    ) -> std::io::Result<()> {
        use std::borrow::Cow;
        let parts: Vec<_> = parts
            .flat_map(|(offset, part)| {
                let (before, rest) = part.split_at(self.before(view, part));
                [(offset, Cow::Owned(before.to_vec())), (offset + before.len() as u64, Cow::Borrowed(rest))]
            })
            .collect();
        let end = parts.last().map_or(0, |(offset, part)| offset + part.len() as u64);
        if file.metadata()?.len() < end {
            file.set_len(end)?;
        }
        for (offset, part) in &parts {
            store(par, file, *offset, part)?;
        }
        file.set_len(end)
    }
}

/// Have the file system set the room aside, so that a full one fails the
/// link here and not a store to the mapping.
fn reserve(file: &File, start: u64, len: u64) -> std::io::Result<()> {
    #[cfg(target_os = "linux")]
    if bald_output_prepopulate::prepopulate_supported_on_file_system(file)
        && let (Ok(start), Ok(len)) = (start.try_into(), len.try_into())
    {
        use nix::errno::Errno;
        let result = nix::fcntl::fallocate(file, nix::fcntl::FallocateFlags::empty(), start, len);
        if let Err(error @ (Errno::ENOSPC | Errno::EDQUOT | Errno::EFBIG)) = result {
            return Err(error.into());
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (file, start, len);
    Ok(())
}

/// Store `bytes` at `offset`, a large run from several threads: writes to
/// one file take turns, stores to its mapping do not.
fn store(par: &bald_par::Par, file: &File, offset: u64, bytes: &[u8]) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use rayon::prelude::*;
        use std::os::unix::fs::FileExt as _;
        const LARGE: usize = 4 << 20;
        const WRITERS: usize = 8;
        if bytes.is_empty() {
            return Ok(());
        }
        if bytes.len() < LARGE || !cfg!(target_os = "linux") {
            return file.write_all_at(bytes, offset);
        }
        let head = (offset.next_multiple_of(PAGES) - offset) as usize;
        let (head, body) = bytes.split_at(head);
        file.write_all_at(head, offset)?;
        let start = offset + head.len() as u64;
        reserve(file, start, body.len() as u64)?;
        // SAFETY: a file of this link's own, long enough for the range, whose
        // other mappings show none of these pages while they are written.
        let mut map = unsafe { memmap2::MmapOptions::new().offset(start).len(body.len()).map_mut(file) }?;
        // Fault large folios, as the image's own writers did.
        let large = !bald_execution::embedded() && bald_large_folio_output::large_folios(file);
        #[cfg(target_os = "linux")]
        if large {
            let _ = map.advise(memmap2::Advice::HugePage);
        }
        let _folios = bald_memory_advice::output_folios_if(|| large);
        let tile = body.len().div_ceil(WRITERS).next_multiple_of(PAGES as usize);
        par.chunks_mut(&mut map, tile).zip(par.chunks(body, tile)).for_each(|(to, from)| to.copy_from_slice(from));
        Ok(())
    }
    #[cfg(not(unix))]
    {
        use std::io::{Seek as _, Write as _};
        let _ = par;
        let mut file = file;
        file.seek(std::io::SeekFrom::Start(offset))?;
        file.write_all(bytes)
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    /// A section that starts in the program's last page and ends in the debug
    /// file, and one stored somewhere else than where the mapping put it.
    #[test]
    fn a_mapping_of_two_files_leaves_each_part_in_its_own() {
        const M: usize = 1 << 20;
        let (at, shift) = (3 * M as u64, 2 * M as u64);
        let program = tempfile::tempfile().unwrap();
        program.set_len(16 * M as u64).unwrap();
        let file = tempfile::tempfile().unwrap();
        file.set_len(14 * M as u64).unwrap();
        let tail = Tail { file: file.try_clone().unwrap(), at, shift };
        // SAFETY: both files are private to the test.
        let mut map = unsafe { MmapMut::map_mut(&program) }.unwrap();
        tail.overlay(&mut map, 16 * M).unwrap();
        for (i, byte) in map.iter_mut().enumerate() {
            *byte = (i * 7 + i / 4096) as u8;
        }
        let image = map.to_vec();
        let start = 3 * M - 100;
        bald_test_support_par::par(|par| {
            let head = vec![9; start - 2 * M];
            let parts = [
                (0, &head[..]),
                (head.len() as u64, &map[start..9 * M]),
                (7 * M as u64, &map[10 * M..15 * M]),
                (12 * M as u64, b"end"),
            ];
            tail.finish(par, &map, parts.into_iter()).unwrap();
            let program_parts =
                [(0, &b"new"[..]), (start as u64, &map[start..start + 200]), (start as u64 + 200, b"end")];
            tail.finish_program(par, &program, &map, program_parts.into_iter()).unwrap();
        });
        drop(map);
        // SAFETY: as above.
        let read = |file: &File| unsafe { memmap2::Mmap::map(file) }.unwrap().to_vec();
        let expected = [&vec![9; start - 2 * M][..], &image[start..9 * M], &image[10 * M..15 * M], b"end"].concat();
        assert!(read(&file) == expected);
        let expected = [b"new", &image[3..start + 200], b"end"].concat();
        assert!(read(&program) == expected);
    }
}
