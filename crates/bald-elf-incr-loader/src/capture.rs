//! Place per-input relocation indices in the ELF64 RELA prefix before publishing them.
use crate::{LoaderSite, encode_sites, key};
use bald_failure::Failure;
use bald_relink_reuse::Session;

/// Position of an emitted RELA record within one input's run.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct RelaIndex(pub usize);

/// A site collected before its input's file offset has been assigned.
pub type CapturedSite = LoaderSite<RelaIndex>;

/// A contiguous run whose entire byte range fits in file-offset arithmetic.
#[derive(Clone, Copy)]
pub struct RelaRun {
    start: u64,
    count: usize,
}

impl RelaRun {
    pub const STRIDE: usize = 24;

    /// Reserve this input's rows in emission order. Empty runs leave the cursor in place.
    #[inline]
    pub fn take(cursor: &mut u64, count: usize) -> Option<Self> {
        let start = *cursor;
        *cursor = start.checked_add((count as u64).checked_mul(Self::STRIDE as u64)?)?;
        Some(Self { start, count })
    }

    #[inline]
    fn offset(self, index: RelaIndex) -> Option<u64> {
        if index.0 >= self.count {
            return None;
        }
        // The constructor checked the exclusive end, including the final complete row.
        Some(self.start + index.0 as u64 * Self::STRIDE as u64)
    }

    fn encode(self, sites: Vec<CapturedSite>) -> Option<Vec<u8>> {
        encode_sites(sites, |index| self.offset(index))
    }

    pub fn record(
        self,
        session: &Session,
        generation: [u8; 16],
        path: &str,
        member: &str,
        sites: Vec<CapturedSite>,
    ) -> Result<(), Failure> {
        if sites.is_empty() || generation == [0; 16] {
            return Err(Failure::Malformed);
        }
        let bytes = self.encode(sites).ok_or(Failure::Malformed)?;
        session.record(key(generation, path, member), &bytes);
        Ok(())
    }
}

#[cfg(test)]
mod tests;
