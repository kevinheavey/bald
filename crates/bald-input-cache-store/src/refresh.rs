//! Only a successful in-place refresh may associate an existing cache with
//! the new output. A replacement already includes the complete header.
use bald_input_cache_format::{CacheHeader, CacheHeaderPatch, CacheOutputIdentity, CodeRoot, Generation, Loaded};
use bald_input_cache_io::{open_loaded_cache, write_all_at};
use std::fs::File;
use std::io::{Error, Result};
use std::path::Path;

/// The exact file whose generation and code root we finished updating.
pub(super) struct Refreshed(File);

impl Refreshed {
    pub(super) fn update(path: &Path, loaded: &Loaded<'_>, root: CodeRoot, generation: Generation) -> Result<Self> {
        let file = open_loaded_cache(path, loaded.file)
            .ok_or_else(|| Error::other("cache changed before generation publication"))?;
        if loaded.code_root != root.bytes() {
            write(&file, CacheHeader::output_identity_patch(loaded.output().disowned()))?;
            write(&file, CacheHeader::code_root_patch(root))?;
        }
        write(&file, CacheHeader::generation_patch(generation))?;
        Ok(Self(file))
    }

    pub(super) fn stamp(self, identity: CacheOutputIdentity) -> Result<()> {
        write(&self.0, CacheHeader::output_identity_patch(identity))
    }
}

fn write<const N: usize>(file: &File, patch: CacheHeaderPatch<N>) -> Result<()> {
    write_all_at(file, patch.bytes(), patch.offset() as u64)
}
