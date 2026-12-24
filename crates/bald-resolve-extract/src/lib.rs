#![expect(clippy::too_many_arguments, reason = "extraction reads many inputs, and its work runs on a Par")]
mod engine;
use anyhow::Result;
use bald_input_materialize::PreParsed;
use bald_input_types::{LoadedFile, ObjectFile, RawInput};
use bald_resolve_extract_demand::DemandCatalog;
use bald_resolve_extract_types::input_ref::{InputRef, input_refs};
use bald_resolve_extract_types::{LtoObjects, Roots, Selection, WhyExtract};

/// Called with each archive member parsed ahead of its selection, on the
/// worker that parsed it.
pub type OnParsed<'a, 'link> = dyn Fn(&bald_par::Par, usize, &'link ObjectFile<'link>) + Sync + 'a;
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
pub fn select_live_pipelined_globs<'link>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[LoadedFile<'link>],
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
fn select_live_inputs<'a, 'link: 'a, T: bald_resolve_extract_types::ExtractionInput<'link>>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &'a [T],
    roots: Roots<'_>,
    pre: Option<&PreParsed<'link>>,
    on_parsed: Option<&OnParsed<'_, 'link>>,
    mut why: Option<&mut Vec<WhyExtract<'link>>>,
    mut catalog: Option<&mut Option<DemandCatalog>>,
    globs: Option<(&[String], usize)>,
) -> Result<Selection>
where
    &'a T: Into<InputRef<'a, 'link>>,
{
    let recorded = why.as_ref().map_or(0, |why| why.len());
    let (why_now, catalog_now) = (why.as_deref_mut(), catalog.as_deref_mut());
    let (selection, unneeded) =
        engine::select(par, storage, files, roots, pre, on_parsed, why_now, catalog_now, None, globs)?;
    if unneeded.is_empty() {
        return Ok(selection);
    }
    why.iter_mut().for_each(|why| why.truncate(recorded));
    select_live_refs(par, storage, input_refs(files), unneeded, roots, pre, on_parsed, why, catalog, globs)
}
/// Select without the libraries `unneeded`, then without those that this leaves
/// unneeded. Few links come here: one copy of the engine serves every input type.
#[inline(never)]
pub fn select_live_refs<'link>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    mut inputs: Vec<InputRef<'_, 'link>>,
    mut unneeded: Vec<usize>,
    roots: Roots<'_>,
    pre: Option<&PreParsed<'link>>,
    on_parsed: Option<&OnParsed<'_, 'link>>,
    mut why: Option<&mut Vec<WhyExtract<'link>>>,
    mut catalog: Option<&mut Option<DemandCatalog>>,
    globs: Option<(&[String], usize)>,
) -> Result<Selection> {
    let recorded = why.as_ref().map_or(0, |why| why.len());
    loop {
        for library in unneeded {
            let InputRef::Dso(dso) = inputs[library] else { unreachable!("only shared libraries are not needed") };
            inputs[library] = InputRef::Absent(dso);
        }
        why.iter_mut().for_each(|why| why.truncate(recorded));
        let (why, catalog) = (why.as_deref_mut(), catalog.as_deref_mut());
        let selection;
        (selection, unneeded) =
            engine::select(par, storage, &inputs, roots, pre, on_parsed, why, catalog, None, globs)?;
        if unneeded.is_empty() {
            return Ok(selection);
        }
    }
}
