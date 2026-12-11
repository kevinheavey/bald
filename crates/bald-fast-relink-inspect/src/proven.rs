//! Objects this invocation already hashed to what the cache has them as.
//!
//! A Cargo relink renames every codegen unit, so each is hashed to prove it
//! unchanged; after a re-placing patch the in-place proof does so first and
//! the re-placing patch's proof then did it again, reading a Rust binary's
//! objects twice. A file whose times are past a timestamp tick (its stamp
//! is not zero) and still read as they did when it was hashed holds what it
//! held: the rule a relink cache keeps for an input it does not read.
use bald_fast_relink_plan::input::FileCheck;
use bald_input_name::{MetadataIdentity, NoteTime};
use std::sync::Mutex;

type Proven = rustc_hash::FxHashMap<String, (u64, MetadataIdentity, NoteTime)>;

static PROVEN: Mutex<Option<Proven>> = Mutex::new(None);

/// Keep that `check`'s file, as `before` describes it, hashed to its
/// recorded digest at `time`; not if its times were racy.
pub(crate) fn note(check: &FileCheck<'_>, before: MetadataIdentity, time: NoteTime) {
    if time.stamp == 0 {
        return;
    }
    let mut proven = PROVEN.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    proven.get_or_insert_default().insert(check.disk_path.to_string(), (check.chash, before, time));
}

/// The time `check`'s file was proven unchanged at, if this invocation did
/// so and its identity and times still read as they did then.
pub(crate) fn recall(check: &FileCheck<'_>, before: MetadataIdentity) -> Option<NoteTime> {
    let (chash, identity, time) = {
        let proven = PROVEN.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        *proven.as_ref()?.get(check.disk_path.as_ref())?
    };
    if chash != check.chash || identity != before {
        return None;
    }
    let path = std::path::Path::new(check.disk_path.as_ref());
    let (metadata, now) = bald_input_cache_io::stat_path(path)?;
    let (current, racy) = bald_input_generation_note::path_note_racy(path, &metadata);
    (now == identity && current == time && !racy).then_some(time)
}
