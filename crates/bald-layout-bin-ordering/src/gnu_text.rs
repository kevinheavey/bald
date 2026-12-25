use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_order::lay_out_reordered;
use bald_layout_placement::{Deletions, Placement};
use bald_layout_script_types::OutSecs;
use bald_par::Par;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};

pub(crate) fn group(name: &[u8]) -> u8 {
    bald_layout_default_names::text_group(name)
}
/// Sort `list`, already in ascending order, by each input's `key` of its
/// section name, keeping that order among equal keys. A comparison sort that
/// looks names up reads two cold section headers a comparison.
pub(crate) fn sort_by_name<'link, K: Ord + Send>(
    par: &Par,
    files: &[FileRef<'link>],
    list: &mut Vec<(u64, InputSectionId)>,
    key: impl Fn(&'link [u8]) -> K + Sync,
) {
    let mut keyed: Vec<_> = (par.iter(&*list))
        .map(|&(offset, section)| {
            let file = files[section.file().index()];
            (key(file.section_name(&file.sections[section.section().index()])), offset, section)
        })
        .collect();
    par.sort_unstable(&mut keyed);
    list.clear();
    list.extend(keyed.into_iter().map(|(_, offset, section)| (offset, section)));
}

/// The inputs of an output section with their offsets, in ascending order.
#[inline(always)]
fn placed_inputs(
    par: &Par,
    placements: &[&mut [Placement]],
    output: bald_layout_merge_types::OutputSectionId,
) -> Vec<(u64, InputSectionId)> {
    let placed = (par.iter(placements).enumerate())
        .map(|(fi, placed)| {
            (placed.iter().enumerate())
                .filter(|(_, place)| place.out_sec.output_section() == Some(output))
                .map(|(si, place)| (place.offset, InputSectionId::from_usize_unchecked(fi, si)))
                .collect()
        })
        .collect();
    let mut list: Vec<(u64, InputSectionId)> = bald_parallel_write::par_flatten(par, placed);
    par.sort_unstable(&mut list);
    list
}

pub fn sort(
    par: &Par,
    files: &[FileRef<'_>],
    deletions: &Deletions,
    outsecs: &mut OutSecs,
    placements: &mut [&mut [Placement]],
    incremental: bool,
) -> anyhow::Result<()> {
    let Some(output) = outsecs.secs.iter().position(|section| section.name.as_ref() == b".text") else {
        return Ok(());
    };
    let output = bald_layout_merge_types::OutputSectionId::from_usize_unchecked(output);
    let mut list = placed_inputs(par, placements, output);
    sort_by_name(par, files, &mut list, |name| {
        let group = group(name);
        (group, if group == 4 { name } else { &[] })
    });
    lay_out_reordered(par, files, deletions, placements, &mut outsecs.secs[output], &list, incremental)
}
