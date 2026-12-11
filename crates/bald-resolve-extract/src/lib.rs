mod engine;
use anyhow::Result;
use bald_input_materialize::PreParsed;
use bald_input_types::{ObjectFile, RawInput};
use bald_resolve_extract_demand::DemandCatalog;
use bald_resolve_extract_types::{LtoObjects, Roots, Selection, WhyExtract};
pub fn select_live_raw<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[RawInput<'link>],
    roots: Roots<'_>,
) -> Result<Option<Vec<bool>>> {
    Ok(select_raw(storage, files, roots)?.map(|selection| selection.live))
}
pub fn select_raw<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[RawInput<'link>],
    roots: Roots<'_>,
) -> Result<Option<Selection>> {
    select_raw_with_options(storage, files, roots, None, None, None)
}
#[inline]
pub fn select_raw_with_options<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[RawInput<'link>],
    roots: Roots<'_>,
    why: Option<&mut Vec<WhyExtract<'link>>>,
    mut catalog: Option<&mut Option<DemandCatalog>>,
    globs: Option<(&[String], usize)>,
) -> Result<Option<Selection>> {
    if let Some(catalog) = catalog.as_deref_mut() {
        *catalog = None;
    }
    if files.iter().any(|file| matches!(file, RawInput::Lto(unit) if unit.syms.is_none())) {
        return Ok(None);
    }
    let lto = LtoObjects { libcalls: roots.lto.libcalls, ..Default::default() };
    let roots = Roots { lto, ..roots };
    Ok(Some(bald_par::temp_root(|par| {
        engine::select_live_inputs(par, storage, files, roots, None, None, why, catalog, None, globs)
    })?))
}
pub fn select_live_raw_pipelined<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[RawInput<'link>],
    roots: Roots<'_>,
    pre: Option<&PreParsed<'link>>,
    on_parsed: Option<&(dyn Fn(usize, &'link ObjectFile<'link>) + Sync)>,
    why: Option<&mut Vec<WhyExtract<'link>>>,
    globs: Option<(&[String], usize)>,
) -> Result<Selection> {
    bald_par::temp_root(|par| {
        engine::select_live_inputs(par, storage, files, roots, pre, on_parsed, why, None, None, globs)
    })
}
// Generic: only tests call it, and the archive driver owns the one
// LoadedFile copy of the engine.
pub fn select_live_pipelined<'link, T: bald_resolve_extract_types::ExtractionInput<'link>>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: Roots<'_>,
    pre: Option<&PreParsed<'link>>,
    on_parsed: Option<&(dyn Fn(usize, &'link ObjectFile<'link>) + Sync)>,
    why: Option<&mut Vec<WhyExtract<'link>>>,
) -> Result<Selection> {
    bald_par::temp_root(|par| {
        engine::select_live_inputs(par, storage, files, roots, pre, on_parsed, why, None, None, None)
    })
}
pub fn select_live_pipelined_globs<'link, T: bald_resolve_extract_types::ExtractionInput<'link>>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: Roots<'_>,
    pre: Option<&PreParsed<'link>>,
    on_parsed: Option<&(dyn Fn(usize, &'link ObjectFile<'link>) + Sync)>,
    why: Option<&mut Vec<WhyExtract<'link>>>,
    globs: Option<(&[String], usize)>,
) -> Result<Selection> {
    bald_par::temp_root(|par| {
        engine::select_live_inputs(par, storage, files, roots, pre, on_parsed, why, None, None, globs)
    })
}
