//! Read-ahead advice for an incremental Mach-O patch's state and output.

use std::sync::atomic::{AtomicBool, Ordering};

static CANCELLED: AtomicBool = AtomicBool::new(false);

/// Stop every read-ahead of this process at its next chunk: the attempt
/// declined, and its link in full parses its inputs next. Reads still in
/// flight then took that parse from ~40 to ~64 ms on rust-analyzer, after
/// a large build had pushed the state and output out of the cache.
pub fn cancel() {
    CANCELLED.store(true, Ordering::Relaxed);
}

/// Advice to read `ranges` of `file`, given a chunk at a time: before the
/// next chunk's advice, reading the last byte of the one before waits for
/// it, so that [`cancel`] leaves at most two chunks in flight. The system
/// reads a whole region's advice at once otherwise, past any cancel.
fn paced(file: &std::fs::File, ranges: &[(u64, u64)]) {
    const CHUNK: u64 = 8 << 20;
    let mut previous: Option<u64> = None;
    let chunks = ranges.iter().flat_map(|&(at, len)| {
        (0..len.div_ceil(CHUNK)).map(move |index| (at + index * CHUNK, (len - index * CHUNK).min(CHUNK)))
    });
    for (at, len) in chunks {
        if CANCELLED.load(Ordering::Relaxed) {
            return;
        }
        bald_macho_incr_image::image::read_ahead(file, &[(at, len)]);
        if let Some(last) = previous.replace(at + len - 1) {
            touch(file, last);
        }
    }
}

#[cfg(unix)]
fn touch(file: &std::fs::File, at: u64) {
    let _ = std::os::unix::fs::FileExt::read_at(file, &mut [0], at);
}

#[cfg(not(unix))]
fn touch(_file: &std::fs::File, _at: u64) {}

/// Have the system read the tables a patch of `output` reads from it: its
/// link-edit data and unwind information. A patched output is a new file
/// whose unchanged pages were never read, or a large build pushed out of the
/// cache since: read one table at a time, under the build's writes, they
/// took the placer ~100-300 ms of waiting.
pub fn read_tables_ahead(output: &std::path::Path) {
    let Ok(file) = std::fs::File::open(output) else {
        return;
    };
    let Some(image) = bald_macho_incr_image::image::OutputImage::read(&file) else {
        return;
    };
    let tables = (image.sections.iter())
        .filter(|section| matches!(section.sectname.as_str(), "__unwind_info" | "__eh_frame"))
        .map(|section| (u64::from(section.offset), section.size));
    let linkedit = image.segment("__LINKEDIT").map(|segment| (segment.fileoff, segment.filesize));
    let ranges: Vec<_> = tables.chain(linkedit).filter(|&(at, len)| at != 0 && len != 0).collect();
    paced(&file, &ranges);
}

/// [`read_ahead`](bald_macho_incr_image::image::read_ahead) of the whole state (`state_len` bytes) and of
/// [`read_tables_ahead`] for `output`, from another thread. On macOS the
/// advice waits about as long as queueing the reads takes (9 ms for typst's
/// 56 MB state), so the caller's checksum starts meanwhile. Hints only:
/// without the thread, none.
pub fn read_ahead_apart(state: &std::fs::File, state_len: u64, output: &std::path::Path) {
    let (state, output) = (state.try_clone(), output.to_owned());
    let _ = std::thread::Builder::new().name("bald-read-ahead".into()).spawn(move || {
        if let Ok(state) = state {
            paced(&state, &[(0, state_len)]);
        }
        read_tables_ahead(&output);
    });
}

/// Have the system read, from another thread, the incremental state and the
/// patch snapshot kept beside `cache`, which an attempt reads whole once it
/// knows what changed. A build pushes them out of the page cache: started
/// with the input proof, their reads overlap its hashing instead of
/// following it (typst's 56 MB state took 18 ms to parse there, 3.5 ms
/// when cached).
pub fn read_patch_files_ahead(cache: &std::path::Path) {
    // (The snapshot is read whole as it is decoded ahead: see
    // `bald_macho_patch_snapshot_ahead`.)
    let files = [bald_macho_incr_state::path_beside(cache)];
    let _ = std::thread::Builder::new().name("bald-read-ahead".into()).spawn(move || {
        for path in files {
            if let Ok(file) = std::fs::File::open(&path)
                && let Ok(metadata) = file.metadata()
            {
                paced(&file, &[(0, metadata.len())]);
            }
        }
    });
}

/// [`read_ahead`](bald_macho_incr_image::image::read_ahead) of `file`'s
/// `ranges`, from another thread: the advice for a few hundred ranges took
/// the caller 8 ms of waiting on macOS. Hints only.
pub fn read_ranges_apart(file: &std::fs::File, ranges: Vec<(u64, u64)>) {
    let Ok(file) = file.try_clone() else { return };
    let _ = std::thread::Builder::new().name("bald-read-ahead".into()).spawn(move || {
        paced(&file, &ranges);
    });
}
