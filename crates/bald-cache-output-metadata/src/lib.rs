use bald_cache_metadata_types::{BuildIdRecord, CacheInvariantError, OutputMetadataKind};
use bald_par::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct OutputSymbolTables {
    symtab_offset: Option<u64>,
    dynsym_offset: Option<u64>,
}

/// Output facts captured together when cache recording enters its finished
/// phase. Individual fields remain optional because stripped output, static
/// output, and links without a build ID are all valid states.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct OutputMetadataSnapshot {
    build_id: Option<BuildIdRecord>,
    symbol_tables: OutputSymbolTables,
    text_slots: bool,
    interior_references: bool,
}

impl OutputMetadataSnapshot {
    pub fn build_id(self) -> Option<BuildIdRecord> {
        self.build_id
    }

    pub fn symbol_tables(self) -> OutputSymbolTables {
        self.symbol_tables
    }

    /// Whether the link gave each `.text` section an `--incremental` slot.
    pub fn text_slots(self) -> bool {
        self.text_slots
    }

    /// Whether some input refers to a function other than by its entry.
    pub fn interior_references(self) -> bool {
        self.interior_references
    }
}

impl OutputSymbolTables {
    pub fn symtab_offset(self) -> Option<u64> {
        self.symtab_offset
    }

    pub fn dynsym_offset(self) -> Option<u64> {
        self.dynsym_offset
    }
}

/// Output facts published by independent write tasks. They share one small
/// state object so teardown takes one coherent post-write snapshot instead
/// of consulting independently initialized cells.
#[derive(Default)]
pub struct OutputMetadata {
    state: Mutex<OutputMetadataSnapshot>,
}

impl OutputMetadata {
    /// Publish one output fact; `set` returns whether it was already set.
    fn publish(
        &self,
        finished: &AtomicBool,
        kind: OutputMetadataKind,
        set: impl FnOnce(&mut OutputMetadataSnapshot) -> bool + Send,
    ) -> Result<(), CacheInvariantError> {
        self.state.with(|state| {
            ensure_recording(finished)?;
            if set(state) {
                return Err(CacheInvariantError::DuplicateOutputMetadata(kind));
            }
            Ok(())
        })
    }

    pub fn record_build_id(&self, finished: &AtomicBool, record: BuildIdRecord) -> Result<(), CacheInvariantError> {
        self.publish(finished, OutputMetadataKind::BuildId, |state| state.build_id.replace(record).is_some())
    }

    pub fn record_symtab(&self, finished: &AtomicBool, offset: u64) -> Result<(), CacheInvariantError> {
        self.publish(finished, OutputMetadataKind::SymbolTable, |state| {
            state.symbol_tables.symtab_offset.replace(offset).is_some()
        })
    }

    pub fn record_dynsym(&self, finished: &AtomicBool, offset: u64) -> Result<(), CacheInvariantError> {
        self.publish(finished, OutputMetadataKind::DynamicSymbolTable, |state| {
            state.symbol_tables.dynsym_offset.replace(offset).is_some()
        })
    }

    /// The link gave each `.text` section a slot to grow in. Unsaid, a patch
    /// takes the image to have none and keeps every section's size.
    pub fn record_text_slots(&self) {
        self.state.with(|state| state.text_slots = true);
    }

    /// Some input refers to a function other than by its entry: a jump left
    /// where the function was does not serve that reference.
    pub fn record_interior_references(&self) {
        self.state.with(|state| state.interior_references = true);
    }

    pub fn snapshot(&self) -> OutputMetadataSnapshot {
        self.state.with(|state| *state)
    }
}

#[inline]
pub fn ensure_recording(finished: &AtomicBool) -> Result<(), CacheInvariantError> {
    if finished.load(Ordering::Acquire) { Err(CacheInvariantError::RecordingAlreadyFinished) } else { Ok(()) }
}

#[cfg(test)]
mod tests;
