//! Where resolution's middle stage comes from: the shard walk over phase 1's
//! occurrences, or (with `symbol-db-producer`) the symbol db's producer for
//! links whose every name is plain, phase 1 then computed only on fallback.
use bald_input_storage::LinkStorage;
use bald_input_types::FileRef;
use bald_resolve_shards::{Phase1, ResolveMid, ResolvePolicy, resolve_mid as walk, resolve_phase1};

/// Phase 1, computed beside COMDAT selection, or left for resolution.
pub enum Phase1Input<'a, 'link> {
    Ready(Box<Phase1<'link>>),
    Deferred { wrap: &'a [String], lld: bool, keyed: bool },
}

pub fn resolve_mid<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    phase1: Phase1Input<'_, 'link>,
    policy: ResolvePolicy<'_>,
) -> anyhow::Result<ResolveMid<'link>> {
    #[cfg(feature = "symbol-db-producer")]
    if let Phase1Input::Deferred { wrap: [], .. } = phase1 {
        let db = bald_resolve_symbol_db::Policy {
            relocatable: policy.relocatable,
            lld_duplicates: policy.lld_duplicates,
            allow_multiple_def: policy.allow_multiple_def,
        };
        if let Some(mid) = bald_resolve_symbol_db::produce::produce(storage, files, discarded, db, policy.def_sections)
        {
            return Ok(mid);
        }
    }
    let phase1 = match phase1 {
        Phase1Input::Ready(phase1) => *phase1,
        Phase1Input::Deferred { wrap, lld, keyed } => resolve_phase1(storage, files, wrap, lld, keyed)?,
    };
    Ok(walk(storage, files, discarded, phase1, policy))
}
