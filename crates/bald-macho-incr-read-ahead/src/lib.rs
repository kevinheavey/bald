//! Read-ahead advice for an incremental Mach-O patch's state and output.

use std::sync::atomic::{AtomicBool, Ordering};

/// What is read ahead at a time.
const CHUNK: u64 = 8 << 20;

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

/// A part of the incremental state to read ahead.
#[derive(Clone, Copy, Eq, PartialEq)]
pub enum StatePart {
    /// Its first 8 MB: read before the changed inputs are known, which
    /// is all of a small program's state and little to waste on a patch of
    /// plain bytes.
    Head,
    /// What follows, for a patch that will read it whole.
    Rest,
}

impl StatePart {
    /// The (offset, length) of this part of a state of `len` bytes.
    fn range(self, len: u64) -> (u64, u64) {
        match self {
            Self::Head => (0, len.min(CHUNK)),
            Self::Rest => (len.min(CHUNK), len.saturating_sub(CHUNK)),
        }
    }
}

/// Have the system read, from another thread, `part` of the incremental
/// state kept beside `cache`, which the general placer reads whole. A build
/// pushes it out of the page cache: started with the input proof, its read
/// overlaps the hashing instead of following it (typst's 56 MB state took
/// 18 ms to parse there, 3.5 ms when cached). A patch of plain bytes reads
/// only the names in it, and waits for the disk under the rest. Hints only.
pub fn read_state_ahead(cache: &std::path::Path, part: StatePart) {
    // (The snapshot is read whole as it is decoded ahead: see
    // `bald_macho_patch_snapshot_ahead`.)
    let path = bald_macho_incr_state::path_beside(cache);
    let _ = std::thread::Builder::new().name("bald-read-ahead".into()).spawn(move || {
        if let Ok(file) = std::fs::File::open(&path)
            && let Ok(metadata) = file.metadata()
        {
            paced(&file, &[part.range(metadata.len())]);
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

#[cfg(test)]
mod tests {
    use super::{CHUNK, StatePart};

    #[test]
    fn the_two_parts_cover_a_state_once() {
        for len in [0, 1, CHUNK - 1, CHUNK, CHUNK + 1, 15 * CHUNK] {
            let (head, rest) = (StatePart::Head.range(len), StatePart::Rest.range(len));
            assert_eq!(head.0, 0);
            assert_eq!(head.1, rest.0);
            assert_eq!(rest.0 + rest.1, len);
            assert!(head.1 <= CHUNK);
        }
    }
}
