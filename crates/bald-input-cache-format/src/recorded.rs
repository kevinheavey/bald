//! The command a cache was recorded for, decoded from its two header hashes.
//!
//! On disk each hash is a `u64` where zero means "absent". Writers keep that
//! encoding; readers decode it once here instead of testing for zero.
use std::num::NonZeroU64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordedCommand {
    /// Neither hash: the link vetoed the null path, or the cache was disowned.
    Unrecorded,
    /// Only the strict hash: the command must match exactly (a compact null
    /// proof, or a cache whose rename commit has not finished).
    Strict(NonZeroU64),
    /// Both hashes: the command may also match with direct inputs renamed.
    Renamable { strict: NonZeroU64, rename: NonZeroU64 },
    /// A rename hash without a strict one. No writer produces it.
    RenameOnly(NonZeroU64),
}

impl RecordedCommand {
    pub(crate) fn decode(args_hash: u64, rename_args_hash: u64) -> Self {
        match (NonZeroU64::new(args_hash), NonZeroU64::new(rename_args_hash)) {
            (None, None) => Self::Unrecorded,
            (Some(strict), None) => Self::Strict(strict),
            (Some(strict), Some(rename)) => Self::Renamable { strict, rename },
            (None, Some(rename)) => Self::RenameOnly(rename),
        }
    }

    /// The strict command hash, when one was recorded.
    pub fn strict(self) -> Option<NonZeroU64> {
        match self {
            Self::Strict(strict) | Self::Renamable { strict, .. } => Some(strict),
            Self::Unrecorded | Self::RenameOnly(_) => None,
        }
    }

    /// The rename-tolerant command hash, when one was recorded.
    pub fn rename(self) -> Option<NonZeroU64> {
        match self {
            Self::Renamable { rename, .. } | Self::RenameOnly(rename) => Some(rename),
            Self::Unrecorded | Self::Strict(_) => None,
        }
    }
}

/// A full link whose strict argument stream also identifies it after excluding
/// codegen units. Later renames may change the cache's mutable strict hash.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StrictChurn(Option<NonZeroU64>);

impl StrictChurn {
    pub fn from_hashes(strict: u64, churn: u64) -> Self {
        Self(NonZeroU64::new(strict).filter(|strict| strict.get() == churn))
    }

    pub fn for_command(self, strict: Option<NonZeroU64>) -> Option<NonZeroU64> {
        self.0.filter(|&hash| Some(hash) == strict)
    }

    pub(crate) fn decode(stored: u64) -> Self {
        Self(NonZeroU64::new(stored))
    }

    pub(crate) fn encode(self) -> u64 {
        self.0.map_or(0, NonZeroU64::get)
    }
}

#[cfg(test)]
mod tests {
    use super::{NonZeroU64, RecordedCommand};

    #[test]
    fn zero_hashes_decode_as_absent() {
        assert_eq!(RecordedCommand::decode(0, 0), RecordedCommand::Unrecorded);
        assert_eq!(RecordedCommand::decode(7, 0).strict(), NonZeroU64::new(7));
        assert_eq!(RecordedCommand::decode(7, 0).rename(), None);
        assert_eq!(RecordedCommand::decode(7, 9).rename(), NonZeroU64::new(9));
        assert_eq!(RecordedCommand::decode(0, 9).strict(), None);
        assert_eq!(RecordedCommand::decode(0, 9).rename(), NonZeroU64::new(9));
    }
}
