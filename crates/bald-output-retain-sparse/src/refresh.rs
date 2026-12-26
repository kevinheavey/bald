//! Reuse an independent retained copy for same-length edits on Linux.
//! The last link might have changed any bytes. Compare the entire file,
//! including the padding, without mapping a mutable or running program.

use rayon::prelude::*;
use std::fs::File;
use std::io;
use std::os::unix::fs::{FileExt as _, MetadataExt as _, PermissionsExt as _};
use std::path::Path;

const LEAST: u64 = 4 << 20;
const BLOCK: usize = 256 << 10;
const PAGE: usize = 16 << 10;

/// Keep the same-length image at `output` over the previous, stamped
/// copy at `kept`. On failure the caller will make a fresh copy.
pub fn copy(par: &bald_par::Par, output: &Path, kept: &Path, old: &std::fs::Metadata, links: bool) -> Option<()> {
    if old.nlink() != 1 || old.len() < LEAST {
        return None;
    }
    let source = File::open(output).ok()?;
    let before = source.metadata().ok()?;
    // Let the sparse backend handle programs with large holes.
    if !before.is_file() || before.len() != old.len() || before.blocks() < before.len() / 1024 {
        return None;
    }
    let staging =
        tempfile::Builder::new().permissions(std::fs::Permissions::from_mode(0o700)).tempdir_in(kept.parent()?).ok()?;
    let path = staging.path().join("clone");
    let clone = File::create_new(&path).ok()?;
    let (destination, path) = if crate::reflink(&source, &clone).is_ok() {
        (clone, path)
    } else {
        // Nothing may restore a half-written output. Move the old copy
        // out of reach, then check that it is still our file alone.
        // Target a new name. Replacing a temp file here forced ext4 to
        // flush the entire previous copy before the first edit.
        let path = staging.path().join("previous");
        std::fs::rename(kept, &path).ok()?;
        let file = bald_output_spare::claim(&path, &source, std::time::Duration::ZERO)?;
        if bald_input_name::metadata_identity(&file.metadata().ok()?) != bald_input_name::metadata_identity(old) {
            return None;
        }
        update(par, &source, &file, before.len()).ok()?;
        (file, path)
    };
    if !crate::verifies(par, &before, &source.metadata().ok()?, &destination, None, links, None) {
        return None;
    }
    destination.set_permissions(before.permissions()).ok()?;
    destination.set_modified(before.modified().ok()?).ok()?;
    drop(destination);
    std::fs::rename(path, kept).ok()
}

fn update(par: &bald_par::Par, source: &File, copy: &File, len: u64) -> io::Result<()> {
    let blocks = usize::try_from(len.div_ceil(BLOCK as u64)).map_err(io::Error::other)?;
    par.into_iter(0..blocks).with_min_len(8).try_for_each_init(
        || vec![0u8; 2 * BLOCK],
        |scratch, block| {
            let at = block as u64 * BLOCK as u64;
            let size = (len - at).min(BLOCK as u64) as usize;
            let (new, old) = scratch[..2 * size].split_at_mut(size);
            source.read_exact_at(new, at)?;
            copy.read_exact_at(old, at)?;
            if new != old {
                for (i, (new, old)) in new.chunks(PAGE).zip(old.chunks(PAGE)).enumerate() {
                    if new != old {
                        copy.write_all_at(new, at + (i * PAGE) as u64)?;
                    }
                }
            }
            Ok(())
        },
    )
}

#[test]
fn update_checks_both_files_through_the_partial_final_page() {
    let len = 17 * BLOCK + 5;
    let source = tempfile::tempfile().unwrap();
    let copy = tempfile::tempfile().unwrap();
    let mut image = vec![0; len];
    copy.set_len(len as u64).unwrap();
    for at in [0, PAGE - 1, PAGE, BLOCK - 1, BLOCK, 13 * BLOCK + 11, len - 1] {
        image[at] = 77;
    }
    source.write_all_at(&image, 0).unwrap();
    bald_test_support_par::par(|par| {
        let run = || update(par, &source, &copy, len as u64);
        run().unwrap();
        let mut got = vec![0; len];
        copy.read_exact_at(&mut got, 0).unwrap();
        assert_eq!(got, image);
        copy.set_len(len as u64 - 1).unwrap();
        assert_eq!(run().unwrap_err().kind(), io::ErrorKind::UnexpectedEof);
        copy.set_len(len as u64).unwrap();
        source.set_len(len as u64 - 1).unwrap();
        assert_eq!(run().unwrap_err().kind(), io::ErrorKind::UnexpectedEof);
    });
}
