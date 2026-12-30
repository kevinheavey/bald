#![forbid(unsafe_code)]

//! Finds MSVC IR that a thin archive's index leaves out.
//!
//! An indexed /GL member triggers a retry when the native walk selects it.
//! llvm-ar may leave MSVC IR out of the index entirely, so look for that case
//! only on thin libraries and before the normal native walk.

use anyhow::Result;
use bald_input_load::InputContext;
use bald_pe_driver_types::LinkRequest;
use bald_pe_msvc_inputs::thin;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use std::path::{Path, PathBuf};

/// [`detect_thin`] of each archive among a link's inputs, by input. Thousands
/// of thin archives and objects are each touched here first, which on one
/// thread took 130 ms of Chromium's link.
pub fn detect_thin_inputs(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    request: &LinkRequest<'_, '_>,
    active: bool,
    paths: &[PathBuf],
    datas: &[&[u8]],
) -> Vec<Result<()>> {
    let checked = !active && checks_thin(request);
    par.iter(paths)
        .zip(datas)
        .map(
            |(path, data)| {
                if bald_coff_archive::is_archive(data) && checked { check_thin(context, path, data) } else { Ok(()) }
            },
        )
        .collect()
}

/// Whether an unindexed /GL member of a thin archive needs the link's
/// attention: only where it was not told of LTCG.
fn checks_thin(request: &LinkRequest<'_, '_>) -> bool {
    let pe = request.options;
    pe.lld_link && !pe.lld_mingw && pe.msvc_ltcg.is_none()
}

fn check_thin(context: &InputContext<'_>, path: &Path, data: &[u8]) -> Result<()> {
    if thin::is_thin(data)
        && thin::unindexed_ir(path, data, |p| {
            bald_input_load::peek_input(context, p, bald_coff_archive::is_msvc_gl).unwrap_or(false)
        })?
    {
        return Err(anyhow::anyhow!("unindexed /GL input in {}", path.display()).context(bald_coff_archive::MsvcGl));
    }
    Ok(())
}

#[inline]
pub fn detect_thin(
    context: &InputContext<'_>,
    request: &LinkRequest<'_, '_>,
    active: bool,
    path: &Path,
    data: &[u8],
) -> Result<()> {
    if active || !checks_thin(request) { Ok(()) } else { check_thin(context, path, data) }
}
