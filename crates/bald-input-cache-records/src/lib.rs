//! The records a link keeps of its inputs for the cache, written by its
//! teardown child once recording finishes.
use bald_cache_gc_codec::GcPreParts;
use bald_cache_metadata_types::CacheInvariantError;
use bald_cache_output_metadata::OutputMetadataSnapshot;
use bald_input_cache_format::MergeScanSec;
use bald_input_cache_types::{FdeOutputSlot, SectionCopyRecord, SectionDeletion, SymbolSlot};
use bald_input_note::Note;
use bald_input_types::{CacheRecordId, DynamicSymbolId, GsymMeta, SectionId, SectionNameLength, SymbolTableId};
use std::path::PathBuf;

/// One parsed input's cache record, filled in by the link's phases.
pub struct Record<'link> {
    pub path: &'link str,
    pub size: u64,
    pub mtime_ns: u64,
    pub stamp: u32,
    pub nsyms: u32,
    pub first_global: u32,
    pub strtab_len: u64,
    pub symtab_hash: u64,
    pub meta: &'link [GsymMeta],
    pub sig: &'link [GsymMeta],
    pub seclens: &'link [SectionNameLength],
    pub gcpre: Option<GcPreParts<'link>>,
    pub mergescan: Vec<MergeScanSec<'link>>,
    pub data: &'link [u8],
    /// Output placements of this file's copied sections, recorded by the
    /// write phase.
    pub jobs: Vec<SectionCopyRecord>,
    /// Sorted inputs whose contents control a derived output encoding.
    pub opaque: Box<[SectionId]>,
    /// Relaxation deletions in those sections, recorded with them.
    pub deletions: Vec<SectionDeletion>,
    /// Input/output symtab indices for st_size repairs.
    pub sym_slots: Vec<SymbolSlot<SymbolTableId>>,
    /// FDE input offsets and absolute output pc_range offsets from the unwind writer.
    pub fde_slots: Vec<FdeOutputSlot>,
    /// Input/output dynsym indices for exported st_size repairs.
    pub dynsym_slots: Vec<SymbolSlot<DynamicSymbolId>>,
}

/// Give the records of archive members the paths that `path` finds for them.
/// Every other record stays as it is.
pub fn rename_members<'link>(
    records: &mut [Record<'link>],
    mut path: impl FnMut(&Record<'link>) -> Option<&'link str>,
) {
    for record in records {
        let found = if record.path.ends_with(')') { path(record) } else { None };
        record.path = found.unwrap_or(record.path);
    }
}

/// The records registered so far, indexed by [`CacheRecordId`].
#[derive(Default)]
pub struct PendingRecords<'link> {
    pub entries: Vec<Record<'link>>,
    // Each extraction registers a contiguous batch of patch records. It
    // did not run lookup with a file key. Keep that fact off the wire.
    members: Vec<std::ops::Range<usize>>,
}

impl<'link> PendingRecords<'link> {
    /// Append a contiguous batch, checking that its indices can be represented.
    pub fn extend(&mut self, records: Vec<Record<'link>>) -> Option<usize> {
        let first = self.entries.len();
        CacheRecordId::from_index(first.checked_add(records.len())?)?;
        self.entries.extend(records);
        Some(first)
    }

    /// Register objects loaded without a parse-cache key. Their placements
    /// and symbols support patching. Only a keyed parse can validate GC
    /// and merge scans, even for a member with a file name of its own.
    pub fn push_members(&mut self, records: Vec<Record<'link>>) -> Option<usize> {
        let first = self.extend(records)?;
        self.members.push(first..self.entries.len());
        Some(first)
    }

    /// A registered member still signals a miss. Return `None` for it
    /// after checking the ID just as for an ordinary recording.
    pub fn scan_mut(&mut self, record: CacheRecordId) -> Result<Option<&mut Record<'link>>, CacheInvariantError> {
        let i = record.index();
        let next = self.members.partition_point(|r| r.end <= i);
        let member = self.members.get(next).is_some_and(|r| r.contains(&i));
        let entry = self.record_mut(record)?;
        Ok((!member).then_some(entry))
    }

    pub fn record_mut(&mut self, record: CacheRecordId) -> Result<&mut Record<'link>, CacheInvariantError> {
        let registered = self.entries.len();
        self.entries
            .get_mut(record.index())
            .ok_or(CacheInvariantError::UnknownRecord { index: record.index(), registered })
    }
}

/// What recording gathered, handed to the teardown child to write.
pub struct PendingCacheData<'link> {
    pub generation: bald_input_cache_format::Generation,
    pub code_root: bald_input_cache_format::CodeRoot,
    pub records: Vec<Record<'link>>,
    pub notes: Vec<Note<'link>>,
    pub dependency_order: Vec<PathBuf>,
    pub misses: Vec<String>,
    pub direct_inputs: Vec<&'link str>,
    pub output: OutputMetadataSnapshot,
}

#[cfg(test)]
mod tests;
