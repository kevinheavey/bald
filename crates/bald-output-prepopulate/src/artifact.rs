//! Write an ordered sequence of pieces into a staged output.
use bald_error::implementation::io_context_message as io_msg;
#[cfg(target_os = "linux")]
use bald_failure::Failure;
use bald_output_io::OutputTransaction;
use std::path::Path;

/// Use the link's pool for large, fresh staging files on ext4.
/// All other destinations follow the usual sequential write path.
pub fn write(par: &bald_par::Par, path: &Path, parts: &[&[u8]], transaction: &OutputTransaction) -> anyhow::Result<()> {
    let mut file = bald_output_io::create_artifact(par, path, transaction)?;
    #[cfg(target_os = "linux")]
    if transaction.resolve(path).as_ref() != path && write_mapped(par, &file, &Pieces::new(parts), false).is_ok() {
        return Ok(());
    }
    parts
        .iter()
        .try_for_each(|part| bald_output_io::write_in_pieces(&mut file, part))
        .map_err(|e| io_msg(e, format!("cannot write output artifact {}", path.display())))
}

/// Contents that can be produced from any offset.
pub trait Contents: Sync {
    fn size(&self) -> usize;
    /// Store the bytes from `offset` on, which `to` does not read.
    fn fill(&self, offset: usize, to: &mut [u8]);
}

/// Like [`write`], for contents that need not be in memory: they are filled
/// in where they belong, or a buffer at a time.
pub fn write_contents(
    par: &bald_par::Par,
    path: &Path,
    contents: &impl Contents,
    transaction: &OutputTransaction,
) -> anyhow::Result<()> {
    let mut file = bald_output_io::create_artifact(par, path, transaction)?;
    #[cfg(target_os = "linux")]
    if transaction.resolve(path).as_ref() != path && write_mapped(par, &file, contents, false).is_ok() {
        return Ok(());
    }
    let mut buffer = vec![0; contents.size().min(8 << 20)];
    for offset in (0..contents.size()).step_by(buffer.len().max(1)) {
        let bytes = buffer.len().min(contents.size() - offset);
        contents.fill(offset, &mut buffer[..bytes]);
        bald_output_io::write_in_pieces(&mut file, &buffer[..bytes])
            .map_err(|e| io_msg(e, format!("cannot write output artifact {}", path.display())))?;
    }
    Ok(())
}

/// Pieces in memory, and where each one starts.
#[cfg(target_os = "linux")]
struct Pieces<'a> {
    parts: &'a [&'a [u8]],
    starts: Vec<usize>,
    size: usize,
}

#[cfg(target_os = "linux")]
impl<'a> Pieces<'a> {
    fn new(parts: &'a [&'a [u8]]) -> Self {
        let mut size = 0;
        let starts = (parts.iter())
            .map(|part| {
                let start = size;
                size += part.len();
                start
            })
            .collect();
        Self { parts, starts, size }
    }
}

#[cfg(target_os = "linux")]
impl Contents for Pieces<'_> {
    fn size(&self) -> usize {
        self.size
    }

    fn fill(&self, offset: usize, mut to: &mut [u8]) {
        let index = self.starts.partition_point(|&start| start <= offset) - 1;
        let mut skip = offset - self.starts[index];
        for part in &self.parts[index..] {
            let from = &part[skip..];
            let (head, rest) = to.split_at_mut(to.len().min(from.len()));
            head.copy_from_slice(&from[..head.len()]);
            if rest.is_empty() {
                return;
            }
            to = rest;
            skip = 0;
        }
        unreachable!("the range is inside the total length of all pieces");
    }
}

/// Overwrite a completed ELF on the transaction's private staging file.
/// The caller has dropped the ELF mapping and will set the final length.
pub fn replace(
    par: &bald_par::Par,
    file: &std::fs::File,
    parts: &[&[u8]],
    path: &Path,
    transaction: &OutputTransaction,
) -> bool {
    #[cfg(target_os = "linux")]
    {
        transaction.resolve(path).as_ref() != path && write_mapped(par, file, &Pieces::new(parts), true).is_ok()
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (par, file, parts, path, transaction);
        false
    }
}

/// Only the transaction's private staging file can be mapped here. Reserve
/// the entire extent before the first write. Neither fallocate nor mmap
/// advances the file cursor, so a failed mapping, even after earlier
/// windows, leaves the sequential fallback ready to rewrite from byte zero.
#[cfg(target_os = "linux")]
fn write_mapped(
    par: &bald_par::Par,
    file: &std::fs::File,
    contents: &impl Contents,
    replace: bool,
) -> Result<(), Failure> {
    use nix::fcntl::{FallocateFlags, fallocate};
    use nix::sys::statfs::{EXT4_SUPER_MAGIC, fstatfs};
    use rayon::prelude::*;
    let len = contents.size();
    // Replacing an ELF can reuse populated pages even with one writer.
    // Extra mapping work pays off at a larger size than a new side file.
    let minimum = if replace { 96 << 20 } else { 16 << 20 };
    if len < minimum
        || rayon::current_num_threads() < 2
        || fstatfs(file).map_err(|_| Failure::Io)?.filesystem_type() != EXT4_SUPER_MAGIC
    {
        return Err(Failure::Unproven);
    }
    let metadata = file.metadata().map_err(|_| Failure::Io)?;
    if !metadata.is_file() || (!replace && metadata.len() != 0) {
        return Err(Failure::Unproven);
    }
    fallocate(file, FallocateFlags::empty(), 0, len.try_into().map_err(|_| Failure::DoesNotFit)?)
        .map_err(|_| Failure::Io)?;
    // Map one window at a time to bound the resident set on multi-GiB files.
    let large = !bald_execution::embedded() && bald_large_folio_output::large_folios(file);
    let _folios = bald_memory_advice::output_folios_if(|| large);
    const WINDOW: usize = 128 << 20;
    for offset in (0..len).step_by(WINDOW) {
        let count = (len - offset).min(WINDOW);
        // SAFETY: private transaction-owned regular file with space reserved for
        // the whole image. Each worker receives disjoint output bytes.
        let mut map = unsafe { memmap2::MmapOptions::new().offset(offset as u64).len(count).map_mut(file) }
            .map_err(|_| Failure::Io)?;
        if large {
            let _ = map.advise(memmap2::Advice::HugePage);
        }
        // Schedule by byte range even when the pieces are small or uneven.
        // At most eight writers can fault concurrently on the output.
        let tile = count.div_ceil(8).next_multiple_of(64 << 10).max(512 << 10);
        par.chunks_mut(&mut map, tile).enumerate().for_each(|(i, dest)| contents.fill(offset + i * tile, dest));
    }
    Ok(())
}

#[test]
fn writing_unaligned_pieces_preserves_the_complete_artifact_until_publish() {
    bald_test_support_par::par(|par| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("link.map");
        std::fs::write(&path, b"old").unwrap();
        let payload = vec![47; (16 << 20) + 1];
        let parts: [&[u8]; 4] = [b"header", &[], &payload, b"end"];
        let transaction = OutputTransaction::default();
        write(par, &path, &parts, &transaction).unwrap();
        transaction.rollback().unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"old");
        let transaction = OutputTransaction::default();
        write(par, &path, &parts, &transaction).unwrap();
        transaction.publish(par).unwrap();
        assert!(std::fs::read(path).unwrap() == parts.concat());
    });
}

#[test]
fn writing_fragments_across_tiles_preserves_empty_unaligned_and_repeated_parts() {
    bald_test_support_par::par(|par| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("link.map");
        let body: Vec<u8> = (0..(16 << 20) + 77).map(|i| (i ^ (i >> 11)) as u8).collect();
        let mut parts: Vec<&[u8]> = vec![b"", b"head", b""];
        for chunk in body.chunks(13_827) {
            parts.extend([chunk, b"", b"\n"]);
        }
        parts.extend([&body[..100_003], b"", b"last", b""]);
        let transaction = OutputTransaction::default();
        write(par, &path, &parts, &transaction).unwrap();
        transaction.publish(par).unwrap();
        assert!(std::fs::read(path).unwrap() == parts.concat());
    });
}
