//! Reuse an independent retained copy for same-length edits on Linux.
//! The last link might have changed any bytes. Compare the entire file,
//! including the padding, without mapping a mutable or running program.

use bald_failure::Failure;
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
pub fn copy(
    par: &bald_par::Par,
    output: &Path,
    kept: &Path,
    old: &std::fs::Metadata,
    links: bool,
) -> Result<(), Failure> {
    if old.nlink() != 1 || old.len() < LEAST {
        return Err(Failure::Unproven);
    }
    refresh(par, output, kept, Some(old), links)
}

/// As [`copy`] after the last retained file was moved back to the output.
/// Reuse the previous program only if the build has dropped every name
/// for it except the spare, and an exclusive lease proves nobody holds it.
pub fn restored(par: &bald_par::Par, output: &Path, kept: &Path, links: bool) -> Result<(), Failure> {
    refresh(par, output, kept, None, links)
}

fn refresh(
    par: &bald_par::Par,
    output: &Path,
    kept: &Path,
    old: Option<&std::fs::Metadata>,
    links: bool,
) -> Result<(), Failure> {
    let source = File::open(output).map_err(|_| Failure::Io)?;
    let before = source.metadata().map_err(|_| Failure::Io)?;
    // Let the sparse backend handle programs with large holes.
    if !before.is_file()
        || before.len() < LEAST
        || before.blocks() < before.len() / 1024
        || old.is_some_and(|old| before.len() != old.len())
    {
        return Err(Failure::Unproven);
    }
    let staging = tempfile::Builder::new()
        .permissions(std::fs::Permissions::from_mode(0o700))
        .tempdir_in(kept.parent().ok_or(Failure::Unproven)?)
        .map_err(|_| Failure::Io)?;
    let path = staging.path().join("clone");
    let clone = File::create_new(&path).map_err(|_| Failure::Io)?;
    let mut next_spare = None;
    let (destination, path) = if crate::reflink(&source, &clone).is_ok() {
        (clone, path)
    } else {
        let spare;
        let (from, previous) = if let Some(old) = old {
            (kept, Some(old))
        } else {
            let from = next_spare.insert(bald_output_spare::beside(kept));
            // A large program's cargo uplift may go away just after release.
            // A smaller one is cheap enough to copy without waiting.
            spare = if before.len() >= bald_output_spare::LEAST {
                crate::claim_spare(from, &source, before.len())
            } else {
                bald_output_spare::claim(from, &source, std::time::Duration::ZERO)
            }
            .and_then(|file| file.metadata().ok())
            .filter(|m| m.len() == before.len());
            (from.as_path(), spare.as_ref())
        };
        if let Some(previous) = previous {
            // Nothing may restore or open a half-written output. Move the
            // old file out of reach, then check it is still our file alone.
            // Replacing a temp file here forced ext4 to flush the entire
            // previous copy before the first edit. Use a fresh name.
            let path = staging.path().join("previous");
            std::fs::rename(from, &path).map_err(|_| Failure::Io)?;
            let file = bald_output_spare::claim(&path, &source, std::time::Duration::ZERO).ok_or(Failure::Unproven)?;
            if bald_input_name::metadata_identity(&file.metadata().map_err(|_| Failure::Io)?)
                != bald_input_name::metadata_identity(previous)
            {
                return Err(Failure::Unproven);
            }
            update(par, &source, &file, before.len()).map_err(|_| Failure::Unproven)?;
            (file, path)
        } else {
            crate::copy_guarded(&source, &clone, before.len(), &[]).map_err(|_| Failure::Unproven)?;
            (clone, path)
        }
    };
    if !crate::verifies(par, &before, &source.metadata().map_err(|_| Failure::Io)?, &destination, None, links, None) {
        return Err(Failure::Unproven);
    }
    destination.set_permissions(before.permissions()).map_err(|_| Failure::Io)?;
    destination.set_modified(before.modified().map_err(|_| Failure::Unproven)?).map_err(|_| Failure::Io)?;
    drop(destination);
    std::fs::rename(path, kept).map_err(|_| Failure::Io)?;
    if let Some(spare) = next_spare {
        bald_output_spare::name(output, &spare);
    }
    Ok(())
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
