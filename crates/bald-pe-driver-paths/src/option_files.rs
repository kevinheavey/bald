//! The files that options name and whose contents go into the image or its PDB.
use anyhow::Result;
use bald_args_pe::PeArgs;
use bald_input_load::{InputContext, mmap_input};
use rustc_hash::FxHashMap;
use std::path::PathBuf;

/// Note them in the relink cache, if there is one. Returns what they hold: the
/// link uses it, and does not open them again. A pipe can be read only once.
pub fn note<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    args: &PeArgs,
) -> Result<FxHashMap<PathBuf, &'link [u8]>> {
    let mut files = FxHashMap::default();
    if !context.cache_recorder().is_enabled() {
        return Ok(files);
    }
    for path in args.manifest_inputs.iter().chain(&args.stub).chain(&args.section_layout) {
        files.insert(path.clone(), mmap_input(par, context, path)?);
    }
    let noted = bald_relink_args::noted(&args.natvis, &args.hashed_files);
    for path in args.pdb_streams.iter().map(|(_, path)| path).chain(noted) {
        if let Ok(data) = mmap_input(par, context, path) {
            files.insert(path.clone(), data);
        } else {
            // The link warns and goes on without one it cannot read, but a
            // later link may find it.
            bald_input_cache_state::note_miss(context.cache_recorder(), path);
        }
    }
    Ok(files)
}
