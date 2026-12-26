//! Whether a link's output is still as its last link left it, for links that prepare a relink cache only where a
//! patch could use one.

use bald_input_cache_format::{Loaded, recorded::RecordedCommand};
use bald_input_cache_state::CacheCommit;
use bald_input_name::MetadataIdentity;
use std::path::{Path, PathBuf};

pub enum PreviousOutput {
    FirstLink,
    Unchanged,
    MovedOrChanged,
}

/// Authority for routing only. Reusing bytes still needs the relink proofs.
#[repr(transparent)]
struct AuthoritativeOutput(MetadataIdentity);

impl AuthoritativeOutput {
    /// What the loaded cache says of `current`, or `None` to ask the mark a
    /// cold link leaves. A cache with its commands withdrawn is either one a
    /// cold link disowned, leaving a newer output and mark, or one whose own
    /// link vetoed its reuse (a side report such as `--why-extract`) and left
    /// this very output: its identity still proves the output unchanged, and
    /// the mark, which only first links refresh, would call it changed.
    fn recorded(loaded: &Loaded<'_>, current: Option<MetadataIdentity>) -> Option<PreviousOutput> {
        let identity = loaded.output().identity();
        if identity.size == u64::MAX {
            return None;
        }
        if loaded.recorded_command() != RecordedCommand::Unrecorded {
            return Some(Self(identity).compare(current));
        }
        (current == Some(identity)).then_some(PreviousOutput::Unchanged)
    }

    fn cold_mark(mark: &[u8]) -> Option<Self> {
        let word = |at: usize| mark.get(at..at + 8).and_then(|bytes| Some(u64::from_le_bytes(bytes.try_into().ok()?)));
        Some(Self(MetadataIdentity { size: word(0)?, mtime_ns: word(8)?, inode: word(16)?, device: word(24)? }))
    }

    fn compare(self, current: Option<MetadataIdentity>) -> PreviousOutput {
        if current == Some(self.0) { PreviousOutput::Unchanged } else { PreviousOutput::MovedOrChanged }
    }
}

/// Whether the output is as its last link left it: by the identity its cache
/// recorded, or a cold link's [`first_mark`]. `None` if routing is unavailable.
/// An output a build renamed after linking (`<name>.tmp` to `<name>`) counts
/// as kept while the renamed file is unchanged and small enough to copy
/// back: the patch restores a copy of it (`bald_output_renamed`), where the
/// format's links can (they give the cache session a rollback).
pub fn previous_output(cache: CacheCommit<'_>) -> Option<PreviousOutput> {
    let output = cache.output_path()?;
    let current = bald_input_cache_io::stat_path(output).map(|(_, identity)| identity).or_else(|| {
        let finds = cache.read().rollback().is_some_and(bald_output_renamed::Rollback::finds_renamed);
        finds.then(|| bald_output_renamed::previous_identity(output)).flatten()
    });
    // A cold link disowns the cache it found: the mark it left is newer.
    if let Some(previous) = cache.read().loaded().and_then(|loaded| AuthoritativeOutput::recorded(loaded, current)) {
        return Some(previous);
    }
    let Ok(mark) = bald_input_cache_io::read_regular(&first_mark(cache.cache_path()?)) else {
        return Some(PreviousOutput::FirstLink);
    };
    Some(AuthoritativeOutput::cold_mark(&mark).map_or(PreviousOutput::MovedOrChanged, |left| left.compare(current)))
}

/// The mark a cold link leaves beside its cache: the identity of the output
/// it left, empty if a build moved it away before the mark was made. Not the
/// output itself, which a build may link under another name and then rename
/// (Firedancer's `-o $@.tmp && mv $@.tmp $@`).
pub fn first_mark(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".linked")
}

/// Leave the [`first_mark`] of a cold link.
pub fn mark(cache: &Path, output: &Path) {
    let bytes = bald_input_cache_io::stat_path(output).map_or_else(Vec::new, |(_, id)| {
        [id.size, id.mtime_ns, id.inode, id.device].into_iter().flat_map(u64::to_le_bytes).collect()
    });
    let _ = bald_input_cache_io::write_regular(&first_mark(cache), &bytes);
}
