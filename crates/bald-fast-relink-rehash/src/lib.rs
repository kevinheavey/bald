//! Whether a rebuilt input holds what the cached link read, found by hashing it again.

use bald_fast_relink_plan::input::FileCheck;
use bald_input_fingerprint::{ProbeHasher, UNKNOWN_CONTENT_HASH};
use bald_input_name::{MetadataIdentity, NoteTime};

mod proven;

/// The most storage a thread keeps for the bytes it hashes.
const MOST_KEPT: u64 = 256 << 10;

/// When a rebuilt object is what the cache has it as, the time it was read
/// at: found by hashing it piece by piece through storage its thread keeps.
/// A header's edit rebuilds hundreds of objects to what they were, and
/// mapping each had every thread wait for the address space.
pub fn unchanged(check: &FileCheck<'_>, observed: Option<MetadataIdentity>) -> Option<NoteTime> {
    thread_local!(static PIECE: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) });
    let path = std::path::Path::new(check.disk_path.as_ref());
    let before = observed.or_else(|| bald_input_cache_io::stat_path(path).map(|(_, id)| id))?;
    // A wide input is hashed in pieces where it is mapped whole.
    let wide = before.size >= bald_input_fingerprint::WIDE as u64;
    // A hash without the debug sections takes the whole object, so only one
    // that fits the thread's storage is read here.
    let sans_debug = bald_input_fingerprint::macho_sans_debug();
    if !cfg!(target_os = "linux")
        || check.chash == UNKNOWN_CONTENT_HASH
        || before.size != check.size
        || wide
        || sans_debug && before.size > MOST_KEPT
    {
        return None;
    }
    // The in-place proof and then the re-placing patch's prove one relink.
    if let Some(time) = proven::recall(check, before) {
        return Some(time);
    }
    let time = PIECE.with_borrow_mut(|piece| {
        // A single small object needs only its own bytes of scratch. Keep larger
        // storage on the thread for subsequent inputs in a rebuild.
        let needed = before.size.clamp(1, MOST_KEPT) as usize;
        if piece.len() < needed {
            piece.resize(needed, 0);
        }
        // An archive's digest is noted where it is read whole.
        let (mut hash, mut archive, mut first) = (ProbeHasher::default(), false, true);
        let mut whole = None;
        let time = bald_input_cache_io::scan_stable_patch_candidate(&check.disk_path, before, piece, |bytes| {
            archive |= std::mem::take(&mut first) && bytes.starts_with(b"!<");
            if !sans_debug {
                hash.write(bytes);
            } else if !archive && bytes.len() as u64 == before.size {
                whole = Some(bald_input_fingerprint::probe_hash(bytes));
            }
        })?;
        let hash = if sans_debug { whole? } else { hash.finish() };
        (!archive && hash == check.chash).then_some(time)
    })?;
    proven::note(check, before, time);
    Some(time)
}
