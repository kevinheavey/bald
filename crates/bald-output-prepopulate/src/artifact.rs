//! Write an ordered sequence of pieces into a new side artifact.
use bald_error::implementation::io_context_message as io_msg;
use bald_output_io::OutputTransaction;
use std::path::Path;

/// Use the link's pool for large, fresh staging files on ext4.
/// All other destinations follow the usual sequential write path.
pub fn write(par: &bald_par::Par, path: &Path, parts: &[&[u8]], transaction: &OutputTransaction) -> anyhow::Result<()> {
    let mut file = bald_output_io::create_artifact(par, path, transaction)?;
    #[cfg(target_os = "linux")]
    if transaction.resolve(path).as_ref() != path && write_mapped(par, &file, parts).is_some() {
        return Ok(());
    }
    parts
        .iter()
        .try_for_each(|part| bald_output_io::write_in_pieces(&mut file, part))
        .map_err(|e| io_msg(e, format!("cannot write output artifact {}", path.display())))
}

/// Only the transaction's fresh staging file can be mapped here. Reserve
/// the entire extent before the first write. Neither fallocate nor mmap
/// advances the file cursor, so a failed mapping, even after earlier
/// windows, leaves the sequential fallback ready to rewrite from byte zero.
#[cfg(target_os = "linux")]
fn write_mapped(par: &bald_par::Par, file: &std::fs::File, parts: &[&[u8]]) -> Option<()> {
    use nix::fcntl::{FallocateFlags, fallocate};
    use nix::sys::statfs::{EXT4_SUPER_MAGIC, fstatfs};
    use rayon::prelude::*;
    let len = parts.iter().try_fold(0usize, |sum, bytes| sum.checked_add(bytes.len()))?;
    if len < 16 << 20 || rayon::current_num_threads() < 2 || fstatfs(file).ok()?.filesystem_type() != EXT4_SUPER_MAGIC {
        return None;
    }
    let metadata = file.metadata().ok()?;
    if !metadata.is_file() || metadata.len() != 0 {
        return None;
    }
    fallocate(file, FallocateFlags::empty(), 0, len.try_into().ok()?).ok()?;
    // Map one window at a time to bound the resident set on multi-GiB files.
    let mut offset = 0;
    for &bytes in parts {
        for part in bytes.chunks(128 << 20) {
            // SAFETY: fresh transaction-owned regular file with space reserved for
            // the whole image. Each worker receives disjoint output bytes.
            let mut map = unsafe { memmap2::MmapOptions::new().offset(offset).len(part.len()).map_mut(file) }.ok()?;
            // More simultaneous writers add contention on ext4 page faults.
            let tile = part.len().div_ceil(8).next_multiple_of(64 << 10).max(512 << 10);
            if part.len() > tile {
                par.chunks_mut(&mut map, tile)
                    .zip(par.chunks(part, tile))
                    .for_each(|(dest, src)| dest.copy_from_slice(src));
            } else {
                map.copy_from_slice(part);
            }
            offset += part.len() as u64;
        }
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
