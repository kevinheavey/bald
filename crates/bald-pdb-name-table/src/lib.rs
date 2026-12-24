#![forbid(unsafe_code)]

//! A PDB's /names stream: the source files and strings that its modules name.

use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_index::index;
use bald_pdb_model::{Module, names};
use bald_pdb_source_names::{ByName, Names};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::num::NonZeroU32;

/// Each /names string's ID. Its keys are owned, so modules can release
/// their symbols while the names are still being looked up.
pub type NameIds = FxHashMap<Box<str>, NonZeroU32>;

/// Both full and stripped tables start with the reserved empty string.
pub fn name_entry(name: &str, offset: NonZeroU32) -> names::Entry {
    names::Entry::new(&bald_input_file_name::restore(name.as_bytes()), offset)
}

pub struct Built {
    pub stream: Vec<u8>,
    pub ids: NameIds,
    /// The IDs of the source files that modules have by theirs.
    pub sources: ByName<u32>,
}

/// The /names stream of `modules` and `extra`, in the order they first name
/// each string.
pub fn build(par: &bald_par::Par, modules: &[Module<'_>], extra: &[String], sources: Option<&Names>) -> Result<Built> {
    fn hashed(name: &str) -> (u64, &[u8]) {
        let mut hasher = rustc_hash::FxHasher::default();
        std::hash::Hash::hash(name.as_bytes(), &mut hasher);
        (std::hash::Hasher::finish(&hasher), name.as_bytes())
    }
    fn strings<'m>(module: &'m Module<'_>) -> Vec<(u64, &'m [u8])> {
        (module.sources.iter().map(String::as_str))
            .chain(module.symbol_names.iter().map(|(_, _, name)| name.as_str()))
            .chain(module.frame_data.iter().map(|(_, program)| program.as_str()))
            .map(hashed)
            .collect()
    }
    let mut candidates: Vec<(u64, &[u8])> = Vec::new();
    let uses = sources.map(|sources| {
        let lists: Vec<_> = modules.iter().map(|module| &module.source_ids[..]).collect();
        (sources, sources.first_uses(par, &lists))
    });
    // Every name in order, hashed in parallel: millions for a large link
    // whose modules have their own strings, mostly repeats, found in parallel
    // too (serially, 114 ms of Chromium's).
    let mut own = par.iter(modules).map(strings).collect::<Vec<_>>().into_iter();
    if let Some((sources, uses)) = &uses {
        // A module's source files come before its other strings.
        let mut done = 0;
        for &(module, _, id) in uses {
            candidates.extend(own.by_ref().take(module - done).flatten());
            done = module;
            candidates.push(hashed(sources.get(id)));
        }
    }
    candidates.extend(own.flatten());
    candidates.extend(extra.iter().map(|name| hashed(name)));
    let first = index::first_occurrences(par, &candidates);
    let mut ids = NameIds::default();
    let mut buffer = vec![0u8];
    for (at, &(_, source)) in candidates.iter().enumerate() {
        if first[at] as usize != at {
            continue;
        }
        let id = u32::try_from(buffer.len()).map_err(|e| int_context(e, "PDB name table exceeds 4 GiB"))?;
        ids.insert(std::str::from_utf8(source)?.into(), NonZeroU32::new(id).context("invalid PDB name offset")?);
        buffer.extend_from_slice(&bald_input_file_name::restore(source));
        buffer.push(0);
    }
    let entries = ids.iter().map(|(name, &id)| name_entry(name, id));
    let stream = names::encode(&buffer, entries)?;
    let sources = uses.map_or_else(
        || Names::default().table(0, []),
        |(sources, uses)| {
            // Each was a candidate, and so has an ID.
            sources.table(0, uses.iter().map(|&(_, _, id)| (id, ids.get(sources.get(id)).map_or(0, |id| id.get()))))
        },
    );
    Ok(Built { stream, ids, sources })
}
