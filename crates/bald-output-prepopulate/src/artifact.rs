//! Write an ordered sequence of pieces into a staged output.
use bald_error::implementation::io_context_message as io_msg;
use bald_output_io::OutputTransaction;
use std::path::Path;

/// Use the link's pool for large, fresh staging files on ext4.
/// All other destinations follow the usual sequential write path.
pub fn write(par: &bald_par::Par, path: &Path, parts: &[&[u8]], transaction: &OutputTransaction) -> anyhow::Result<()> {
    let mut file = bald_output_io::create_artifact(par, path, transaction)?;
    #[cfg(target_os = "linux")]
    if transaction.resolve(path).as_ref() != path && write_mapped(par, &file, parts, false).is_some() {
        return Ok(());
    }
    parts
        .iter()
        .try_for_each(|part| bald_output_io::write_in_pieces(&mut file, part))
        .map_err(|e| io_msg(e, format!("cannot write output artifact {}", path.display())))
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
        transaction.resolve(path).as_ref() != path && write_mapped(par, file, parts, true).is_some()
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
fn write_mapped(par: &bald_par::Par, file: &std::fs::File, parts: &[&[u8]], replace: bool) -> Option<()> {
    use nix::fcntl::{FallocateFlags, fallocate};
    use nix::sys::statfs::{EXT4_SUPER_MAGIC, fstatfs};
    use rayon::prelude::*;
    let len = parts.iter().try_fold(0usize, |sum, bytes| sum.checked_add(bytes.len()))?;
    // Replacing an ELF can reuse populated pages even with one writer.
    // Extra mapping work pays off at a larger size than a new side file.
    let minimum = if replace { 96 << 20 } else { 16 << 20 };
    if len < minimum || rayon::current_num_threads() < 2 || fstatfs(file).ok()?.filesystem_type() != EXT4_SUPER_MAGIC {
        return None;
    }
    let metadata = file.metadata().ok()?;
    if !metadata.is_file() || (!replace && metadata.len() != 0) {
        return None;
    }
    fallocate(file, FallocateFlags::empty(), 0, len.try_into().ok()?).ok()?;
    // Map one window at a time to bound the resident set on multi-GiB files.
    let mut pos = 0;
    let starts: Vec<_> = parts
        .iter()
        .map(|part| {
            let start = pos;
            pos += part.len();
            start
        })
        .collect();
    const WINDOW: usize = 128 << 20;
    for offset in (0..len).step_by(WINDOW) {
        let count = (len - offset).min(WINDOW);
        // SAFETY: private transaction-owned regular file with space reserved for
        // the whole image. Each worker receives disjoint output bytes.
        let mut map = unsafe { memmap2::MmapOptions::new().offset(offset as u64).len(count).map_mut(file) }.ok()?;
        // Schedule by byte range even when the pieces are small or uneven.
        // At most eight writers can fault concurrently on the output.
        let tile = count.div_ceil(8).next_multiple_of(64 << 10).max(512 << 10);
        par.chunks_mut(&mut map, tile).enumerate().for_each(|(i, mut dest)| {
            let from = offset + i * tile;
            let index = starts.partition_point(|&start| start <= from) - 1;
            let mut skip = from - starts[index];
            for part in &parts[index..] {
                let src = &part[skip..];
                let (head, rest) = dest.split_at_mut(dest.len().min(src.len()));
                head.copy_from_slice(&src[..head.len()]);
                if rest.is_empty() {
                    return;
                }
                dest = rest;
                skip = 0;
            }
            unreachable!("window is inside the total length of all pieces");
        });
    }
    Some(())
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
