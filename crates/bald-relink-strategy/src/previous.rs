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
    pub(super) fn recorded(loaded: &Loaded<'_>) -> Option<Self> {
        if loaded.recorded_command() == RecordedCommand::Unrecorded {
            return None;
        }
        let identity = loaded.output().identity();
        (identity.size != u64::MAX).then_some(Self(identity))
    }

    pub(super) fn cold_mark(mark: &[u8]) -> Option<Self> {
        let word = |at: usize| mark.get(at..at + 8).and_then(|bytes| Some(u64::from_le_bytes(bytes.try_into().ok()?)));
        Some(Self(MetadataIdentity { size: word(0)?, mtime_ns: word(8)?, inode: word(16)?, device: word(24)? }))
    }

    pub(super) fn compare(self, current: Option<MetadataIdentity>) -> PreviousOutput {
        if current == Some(self.0) { PreviousOutput::Unchanged } else { PreviousOutput::MovedOrChanged }
    }
}
