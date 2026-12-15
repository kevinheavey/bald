use bald_input_cache_format::{Loaded, recorded::RecordedCommand};
use bald_input_name::MetadataIdentity;

pub(super) enum PreviousOutput {
    FirstLink,
    Unchanged,
    MovedOrChanged,
}

/// Authority for routing only. Reusing bytes still needs the relink proofs.
#[repr(transparent)]
pub(super) struct AuthoritativeOutput(MetadataIdentity);

impl AuthoritativeOutput {
    /// What the loaded cache says of `current`, or `None` to ask the mark a
    /// cold link leaves. A cache with its commands withdrawn is either one a
    /// cold link disowned, leaving a newer output and mark, or one whose own
    /// link vetoed its reuse (a side report such as `--why-extract`) and left
    /// this very output: its identity still proves the output unchanged, and
    /// the mark, which only first links refresh, would call it changed.
    pub(super) fn recorded(loaded: &Loaded<'_>, current: Option<MetadataIdentity>) -> Option<PreviousOutput> {
        let identity = loaded.output().identity();
        if identity.size == u64::MAX {
            return None;
        }
        if loaded.recorded_command() != RecordedCommand::Unrecorded {
            return Some(Self(identity).compare(current));
        }
        (current == Some(identity)).then_some(PreviousOutput::Unchanged)
    }

    pub(super) fn cold_mark(mark: &[u8]) -> Option<Self> {
        let word = |at: usize| mark.get(at..at + 8).and_then(|bytes| Some(u64::from_le_bytes(bytes.try_into().ok()?)));
        Some(Self(MetadataIdentity { size: word(0)?, mtime_ns: word(8)?, inode: word(16)?, device: word(24)? }))
    }

    pub(super) fn compare(self, current: Option<MetadataIdentity>) -> PreviousOutput {
        if current == Some(self.0) { PreviousOutput::Unchanged } else { PreviousOutput::MovedOrChanged }
    }
}
