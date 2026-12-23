//! The dynamic tables with a script's relative relocations in address order.

use crate::{DynamicInputs, write_dynamic};
use anyhow::Result;
use bald_input_types::FileRef;
use bald_layout_types::Layout;
use bald_parallel_write::image::ImageMut;
use bald_resolve_types::Resolution;

/// `write_dynamic`, then [`order`].
pub fn write<'link>(
    par: &bald_par::Par,
    cache: bald_input_cache_state::CacheRecorder<'link>,
    out: &mut ImageMut<'_>,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    inputs: DynamicInputs<'_, 'link>,
    interp_path: &str,
) -> Result<bald_output_plt::RelAddends> {
    let layout = inputs.layout;
    let addends = write_dynamic(par, cache, out, files, resolution, inputs, interp_path)?;
    order(par, out, layout);
    Ok(addends)
}

/// Loaders do not need relative relocations in any order, but images made
/// with a script are edited by tools that take GNU ld's order for granted:
/// Linux's `sorttable` puts the sorted addresses of an arm64 kernel's ftrace
/// table into its relocations in the order it finds these. LLD mode sorts
/// every table by itself.
fn order(par: &bald_par::Par, out: &mut ImageMut<'_>, layout: &Layout<'_>) {
    let Some(dynamic) = layout.dynamic.info.as_deref() else { return };
    let (metadata, sections, arch) = (&dynamic.metadata, &dynamic.layout, layout.target.arch);
    let outsecs = &layout.sections.outsecs;
    if metadata.lld
        || metadata.no_combreloc
        || sections.android_reloc_count != 0
        || outsecs.iter().all(|section| section.script_index().is_none())
    {
        return;
    }
    let stride = arch.reloc_entry_size();
    let mut sort = |start: u64, relative: u64| {
        let (start, size) = (start as usize, (relative * stride) as usize);
        bald_output_reloc_order::relative::sort(par, &mut out[start..start + size], arch);
    };
    let written =
        |id: bald_layout_merge_types::OutputSectionId| Some(&outsecs[id]).filter(|section| !section.is_nobits());
    let groups = sections.input_relocations.as_deref();
    if let Some((start, _, relative)) =
        groups.and_then(|groups| bald_layout_dyn_claims::write::joined(groups, outsecs, stride))
    {
        return sort(start, relative);
    }
    if let Some(section) = sections.rela_dyn_sec.and_then(written) {
        sort(section.offset.get(), sections.relacount);
    }
    for group in groups.into_iter().flat_map(|groups| &groups.groups) {
        if let Some(section) = group.section.and_then(written) {
            sort(section.offset.get(), group.relative);
        }
    }
}
