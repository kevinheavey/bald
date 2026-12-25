//! A fresh output prepared from an estimate far larger than the image (GC
//! dropped most of the inputs) frees its excess extents and dirty pages when
//! cut to size: on ext4, 8 ms for a 128 MiB estimate, on the write's critical
//! path. Write a new working file instead and free the prepared one beside
//! the rest of the link.
//!
//! A file only reserved (`bald_output_reservation`), with no pages prepared,
//! is kept: its excess extents are freed in 1-3 ms beside the writes, where a
//! new file would allocate the whole image serially (Blender release's
//! 805 MiB estimate for a 249 MiB image: 14-20 ms).
//!
//! A prepared file is replaced only when the image is a small part of it.
//! The new file must allocate and fault the whole image again on the
//! critical path, which grows with the image, while the excess the
//! replacement avoids grows with the estimate. With prepared pages, Blender
//! release (3.1x) took 279 ms replaced against 158 ms kept, and libmergedlo
//! release (4x) 256 against 188, on a 96-CPU EPYC with ext4.
use bald_output_io::OutputTransaction;
use bald_output_prepare::OpenedOutput;
use std::path::Path;

/// Whether an estimate of `prepared` bytes for an image of `image` bytes is
/// worth replacing rather than cutting to size.
pub fn oversized(prepared: u64, image: u64) -> bool {
    prepared >= image.saturating_mul(16) && prepared - image >= 32 << 20
}

/// Swap `opened`'s fresh, oversized working file for a new empty one under
/// the same name; the old one is renamed aside (a `.bald-<pid>-` name the
/// leftover sweep knows) and removed, with its mapping, on a thread of its own.
/// Leaves `opened` as it was if any step fails.
#[cfg(unix)]
pub fn replace(opened: &mut OpenedOutput, transaction: &OutputTransaction, path: &Path) -> bool {
    use std::os::unix::fs::OpenOptionsExt as _;
    let Some(working) = transaction.staging().working_path(path) else {
        return false;
    };
    let mut discard = working.clone().into_os_string();
    discard.push("-discard");
    let discard = std::path::PathBuf::from(discard);
    if std::fs::rename(&working, &discard).is_err() {
        return false;
    }
    let fresh = std::fs::OpenOptions::new().read(true).write(true).create_new(true).mode(0o777).open(&working);
    let Ok(fresh) = fresh else {
        let _ = std::fs::rename(&discard, &working);
        return false;
    };
    let old = opened.file.replace(fresh);
    let map = opened.prepared_map.take();
    let free = move || {
        let _ = std::fs::remove_file(&discard);
        drop(map);
        drop(old);
    };
    // Without a thread, free it here.
    let _ = std::thread::Builder::new().name("bald-discard".into()).spawn(free);
    true
}

/// The output file to size for an image of `image` bytes, its prepared
/// mapping, and the file's current length: a fresh oversized one replaced.
/// An output in memory has no file, and is allocated at its size.
pub fn settle(
    file: Option<std::fs::File>,
    prepared_map: Option<memmap2::MmapMut>,
    reused: bool,
    image: u64,
    (transaction, path): (&OutputTransaction, &Path),
) -> std::io::Result<(Option<std::fs::File>, Option<memmap2::MmapMut>, u64)> {
    let len = file.as_ref().map_or(Ok(image), |file| file.metadata().map(|metadata| metadata.len()))?;
    let mut opened = OpenedOutput { file, reused, prepared_map };
    let replaced = !bald_execution::embedded()
        && !reused
        && opened.prepared_map.is_some()
        && oversized(len, image)
        && replace(&mut opened, transaction, path);
    Ok((opened.file, opened.prepared_map, if replaced { 0 } else { len }))
}

/// Cut or extend `file` from `len` bytes to the image's. A fresh one is cut on
/// a thread of its own, to be joined once the image is written, where that is
/// safe.
pub fn resize(
    file: Option<&std::fs::File>,
    reused: bool,
    (len, image): (u64, u64),
) -> std::io::Result<Option<bald_execution::threads::Join<'static, std::io::Result<()>>>> {
    let Some(file) = file else { return Ok(None) };
    if !bald_execution::embedded() && !reused && len > image && !bald_output_policy::resize_loses_mapped_writes(file) {
        let file = file.try_clone()?;
        return Ok(Some(bald_execution::threads::spawn(move || file.set_len(image))));
    }
    file.set_len(image)?;
    Ok(None)
}

#[cfg(not(unix))]
pub fn replace(_: &mut OpenedOutput, _: &OutputTransaction, _: &Path) -> bool {
    false
}
