mod engine;
use anyhow::Result;
use bald_input_materialize::PreParsed;
use bald_input_types::{ObjectFile, RawInput};
use bald_resolve_extract_demand::DemandCatalog;
use bald_resolve_extract_types::without::Without;
use bald_resolve_extract_types::{LtoObjects, Roots, Selection, WhyExtract};

/// Called with each archive member parsed ahead of its selection, on the
/// worker that parsed it.
pub type OnParsed<'a, 'link> = dyn Fn(&bald_par::Par, usize, &'link ObjectFile<'link>) + Sync + 'a;
pub fn select_live_raw<'link>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[RawInput<'link>],
    roots: Roots<'_>,
) -> Result<Option<Vec<bool>>> {
    Ok(select_raw(par, storage, files, roots)?.map(|selection| selection.live))
}
pub fn select_raw<'link>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[RawInput<'link>],
    roots: Roots<'_>,
) -> Result<Option<Selection>> {
    select_raw_with_options(par, storage, files, roots, None, None, None)
}
#[inline]
pub fn select_raw_with_options<'link>(
    par: &bald_par::Par,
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
    Ok(Some(select_live_inputs(par, storage, files, roots, None, None, why, catalog, globs)?))
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn select_live_raw_pipelined<'link>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[RawInput<'link>],
    roots: Roots<'_>,
    pre: Option<&PreParsed<'link>>,
    on_parsed: Option<&OnParsed<'_, 'link>>,
    why: Option<&mut Vec<WhyExtract<'link>>>,
    globs: Option<(&[String], usize)>,
) -> Result<Selection> {
    select_live_inputs(par, storage, files, roots, pre, on_parsed, why, None, globs)
}
// Generic: only tests call it, and the archive driver owns the one
// LoadedFile copy of the engine.
pub fn select_live_pipelined<'link, T: bald_resolve_extract_types::ExtractionInput<'link>>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: Roots<'_>,
    pre: Option<&PreParsed<'link>>,
    on_parsed: Option<&OnParsed<'_, 'link>>,
    why: Option<&mut Vec<WhyExtract<'link>>>,
) -> Result<Selection> {
    select_live_inputs(par, storage, files, roots, pre, on_parsed, why, None, None)
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn select_live_pipelined_globs<'link, T: bald_resolve_extract_types::ExtractionInput<'link>>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: Roots<'_>,
    pre: Option<&PreParsed<'link>>,
    on_parsed: Option<&OnParsed<'_, 'link>>,
    why: Option<&mut Vec<WhyExtract<'link>>>,
    globs: Option<(&[String], usize)>,
) -> Result<Selection> {
    select_live_inputs(par, storage, files, roots, pre, on_parsed, why, None, globs)
}
/// Select, and select again without the --as-needed libraries that turn out
/// not to be needed though archives answered their references: a member that
/// needed one may be gone once another library before it is known to be kept.
/// GNU ld drops such a library with all it refers to.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn select_live_inputs<'link, T: bald_resolve_extract_types::ExtractionInput<'link>>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: Roots<'_>,
    pre: Option<&PreParsed<'link>>,
    on_parsed: Option<&OnParsed<'_, 'link>>,
    mut why: Option<&mut Vec<WhyExtract<'link>>>,
    mut catalog: Option<&mut Option<DemandCatalog>>,
    globs: Option<(&[String], usize)>,
) -> Result<Selection> {
    let recorded = why.as_ref().map_or(0, |why| why.len());
    let (why_now, catalog_now) = (why.as_deref_mut(), catalog.as_deref_mut());
    let (mut selection, mut unneeded) =
        engine::select(par, storage, files, roots, pre, on_parsed, why_now, catalog_now, None, globs)?;
    if unneeded.is_empty() {
        return Ok(selection);
    }
    let mut inputs: Vec<_> = files.iter().map(|file| Without { file, gone: false }).collect();
    while !unneeded.is_empty() {
        for library in unneeded {
            inputs[library].gone = true;
        }
        if let Some(why) = why.as_deref_mut() {
            why.truncate(recorded);
        }
        let (why, catalog) = (why.as_deref_mut(), catalog.as_deref_mut());
        (selection, unneeded) =
            engine::select(par, storage, &inputs, roots, pre, on_parsed, why, catalog, None, globs)?;
    }
    Ok(selection)
}
