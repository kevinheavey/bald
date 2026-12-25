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
    /// Every string's ID, but for source files that modules have by theirs.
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
    // Where the modules' own strings are, and each source file's first use.
    let mut listed: Vec<usize> = Vec::new();
    if let Some((sources, uses)) = &uses {
        // A module's source files come before its other strings.
        let mut done = 0;
        for &(module, _, id) in uses {
            candidates.extend(own.by_ref().take(module - done).flatten());
            done = module;
            listed.push(candidates.len());
            candidates.push(hashed(sources.get(id)));
        }
    }
    candidates.extend(own.flatten());
    candidates.extend(extra.iter().map(|name| hashed(name)));
    let first = index::first_occurrences(par, &candidates);
    // The first of each is written, with a NUL, after the reserved empty
    // string: laid out by blocks in parallel, which then follow each other.
    const BLOCK: usize = 1024;
    struct Laid {
        bytes: Vec<u8>,
        /// Each string's candidate, offset in the block and hash.
        strings: Vec<(usize, usize, u32)>,
    }
    let laid: Vec<Laid> = (par.chunks(&candidates, BLOCK).enumerate())
        .map(|(block, candidates)| {
            let mut laid = Laid { bytes: Vec::new(), strings: Vec::new() };
            for (at, &(_, source)) in candidates.iter().enumerate() {
                let at = block * BLOCK + at;
                if first[at] as usize == at {
                    let wire = bald_input_file_name::restore(source);
                    laid.strings.push((at, laid.bytes.len(), bald_pdb_model::hash_string_v1(&wire)));
                    laid.bytes.extend_from_slice(&wire);
                    laid.bytes.push(0);
                }
            }
            laid
        })
        .collect();
    let mut offsets = vec![0u32; candidates.len()];
    let mut entries = Vec::new();
    let mut parts = vec![vec![0u8]];
    let mut size = 1usize;
    for laid in laid {
        for (at, offset, hash) in laid.strings {
            let offset = u32::try_from(size + offset).map_err(|e| int_context(e, "PDB name table exceeds 4 GiB"))?;
            offsets[at] = offset;
            entries.push(names::Entry::hashed(hash, NonZeroU32::new(offset).context("invalid PDB name offset")?));
        }
        size += laid.bytes.len();
        parts.push(laid.bytes);
    }
    let stream = names::encode(&bald_parallel_write::par_flatten(par, parts), entries.into_iter())?;
    let offset = |at: usize| offsets[first[at] as usize];
    // The strings the modules spell out themselves are looked up again.
    let mut ids = NameIds::default();
    let mut sources_at = listed.iter().copied().peekable();
    for (at, &(_, name)) in candidates.iter().enumerate() {
        if sources_at.next_if_eq(&at).is_none() {
            let id = NonZeroU32::new(offset(at)).context("invalid PDB name offset")?;
            let name = std::str::from_utf8(name)?;
            if !ids.contains_key(name) {
                ids.insert(name.into(), id);
            }
        }
    }
    let sources = uses.map_or_else(
        || Names::default().table(0, []),
        |(sources, uses)| {
            let ids = uses.iter().zip(&listed).map(|(&(_, _, id), &at)| (id, offset(at)));
            sources.table(0, ids)
        },
    );
    Ok(Built { stream, ids, sources })
}
