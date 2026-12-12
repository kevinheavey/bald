//! Writing a linked Mach-O image with its code signature completed: the
//! header pages, which hold the UUID, and the link-edit data last.
#[cfg(unix)]
use anyhow::Context as _;
use anyhow::Result;
use bald_macho_link as macho_layout;
#[cfg(not(unix))]
use bald_output_io::{OutputMode, OutputTransaction, write_file};
use std::path::Path;

/// Complete the signature and write whatever of the image `emit` did not
/// already write early: the header pages, which hold the UUID, and the
/// link-edit data, which ends in the signature.
#[cfg(unix)]
pub fn write_signed(
    par: &bald_par::Par,
    path: &Path,
    file: &std::fs::File,
    linked: macho_layout::LinkedImage,
    digests: Option<&bald_input_cache_io::output_digest::OutputDigests>,
    patch: Option<&mut Vec<[u8; 32]>>,
) -> Result<Option<[u8; 16]>> {
    use std::os::unix::fs::{FileExt as _, PermissionsExt as _};
    let macho_layout::LinkedImage { mut image, holes, mut linkedit, linkedit_start: base, early, signature, .. } =
        linked;
    let head = early.as_ref().map_or(image.len(), |early| early.remaining(&image).len());
    let [uuid, blob] = signature.deferred(&image);
    // Everything but the UUID's pages and the signature is final; write it
    // while the page hashes are taken.
    let (written, mut hashes) = {
        par.join(
            |_| -> std::io::Result<()> {
                let end = uuid.start.min(head);
                let write = |range: std::ops::Range<usize>| {
                    let at = range.start as u64;
                    bald_macho_linkedit::write_around_holes(file, &image[range], at, &holes)
                };
                write(0..end)?;
                if uuid.end < head {
                    write(uuid.end..head)?;
                }
                file.write_all_at(&linkedit[..blob.start - base], base as u64)?;
                file.write_all_at(&linkedit[blob.end - base..], blob.end as u64)
            },
            |par| bald_macho_finish_emit::signed_page_hashes(par, &image, &linkedit, base, &signature, early),
        )
    };
    written.with_context(|| format!("cannot write {}", path.display()))?;
    let written_uuid =
        bald_macho_finish_emit::complete_signature(&mut image, &mut linkedit, base, &signature, &mut hashes)?;
    if let Some(patch) = patch.filter(|_| signature.unsigned()) {
        *patch = hashes;
    }
    file.write_all_at(&image[uuid.clone()], uuid.start as u64)
        .and_then(|()| file.write_all_at(&linkedit[blob.start - base..blob.end - base], blob.start as u64))
        .with_context(|| format!("cannot write {}", path.display()))?;
    // The file is the image, then its link-edit data, all final now.
    if let Some(digests) = digests.filter(|_| base == image.len()) {
        digests.note_written(par, path, &[&image, &linkedit]);
    }
    file.set_permissions(std::fs::Permissions::from_mode(bald_output_stage::output_mode(true)))
        .with_context(|| format!("cannot set permissions on {}", path.display()))?;
    Ok(written_uuid)
}

#[cfg(not(unix))]
pub fn write_signed(
    par: &bald_par::Par,
    path: &Path,
    linked: macho_layout::LinkedImage,
    transaction: &OutputTransaction,
    patch: Option<&mut Vec<[u8; 32]>>,
) -> Result<Option<[u8; 16]>> {
    let macho_layout::LinkedImage { mut image, mut linkedit, linkedit_start, signature, .. } = linked;
    let mut hashes =
        bald_macho_finish_emit::signed_page_hashes(par, &image, &linkedit, linkedit_start, &signature, None);
    let uuid =
        bald_macho_finish_emit::complete_signature(&mut image, &mut linkedit, linkedit_start, &signature, &mut hashes)?;
    if let Some(patch) = patch.filter(|_| signature.unsigned()) {
        *patch = hashes;
    }
    image.extend_from_slice(&linkedit);
    write_file(par, path, &image, transaction, OutputMode::Executable)?;
    Ok(uuid)
}
