//! Shared definitions can bind or enlarge regular COMMON storage.
mod late;
mod lld;
mod references;
mod replay;
mod simple;
use bald_dynamic::SharedObject;
use bald_input_types::FileRef;
use bald_resolve_types::Resolution;

/// Input positions are already normalized by load_order::positions.
pub struct CommonInputs<'a> {
    pub common_bindings: &'a [bald_lto_abi::CommonBinding],
    pub ranks: bald_layout_dyn_demand::ranks::InputRanks<'a>,
    pub discarded: &'a [Option<Vec<bool>>],
    /// GNU's DT_NEEDED search, whose libraries are read after the line.
    pub needed: Option<&'a bald_layout_dyn_common::needed::NeededLibraries<'a>>,
    pub version_script: Option<&'a bald_version_script::VersionScript>,
}

pub fn bind(
    par: &bald_par::Par,
    resolution: &mut Resolution<'_>,
    dsos: &[SharedObject<'_>],
    files: &[FileRef<'_>],
    input: &CommonInputs<'_>,
    lld: bool,
) -> anyhow::Result<()> {
    if lld {
        lld::grow(par, resolution, dsos, files, input.ranks, input.version_script);
        return Ok(());
    }
    if !(input.common_bindings.is_empty() && simple::bind(resolution, dsos, files)) {
        replay::bind(par, resolution, dsos, files, input)?;
    }
    match input.needed {
        Some(needed) => late::enlarge(par, resolution, dsos, files, input.ranks, needed),
        None => Ok(()),
    }
}

pub fn after_gc(
    resolution: &mut Resolution<'_>,
    files: &[FileRef<'_>],
    dsos: &[SharedObject<'_>],
    discarded: &[Option<Vec<bool>>],
) -> anyhow::Result<()> {
    references::after_gc(resolution, files, dsos, discarded)
}
