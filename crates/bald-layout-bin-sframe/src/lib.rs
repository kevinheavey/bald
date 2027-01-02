//! `.sframe`: its inputs bin into their output section like any other; a
//! final link then takes them back out and merges them into one table
//! (`bald-sframe`), sized here now that every function's liveness is known.

use anyhow::Result;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::{DROPPED, Placement, Placements};
use bald_layout_script_types::OutSecs;
use bald_layout_types::MetadataSection;
use rayon::prelude::*;

/// The merged `.sframe`, or `None` when there is none to merge: no inputs,
/// a target without SFrame (`relocation` is `None`, as for `-r` and
/// scripted links), or an error for inputs that cannot be merged safely.
pub fn merge(
    par: &bald_par::Par,
    files: &[FileRef],
    placements: &mut [Placements],
    outsecs: &mut OutSecs,
    relocation: Option<u32>,
) -> Result<Option<MetadataSection<bald_sframe::Plan>>> {
    let (Some(relocation), Some(&output)) = (relocation, outsecs.by_name.get(&b".sframe"[..])) else {
        return Ok(None);
    };
    let inputs: Vec<InputSectionId> = {
        (par.iter(&*placements).enumerate())
            .flat_map_iter(|(file, placements)| {
                tables(file, placements.iter().enumerate(), output, move |section| {
                    files[file].sections[section].sh_size
                })
            })
            .collect()
    };
    if inputs.is_empty() {
        return Ok(None);
    }
    let plan = match bald_sframe::plan(par, files, placements, &inputs, relocation)? {
        Ok(plan) => plan,
        Err(reason) => {
            anyhow::bail!("cannot merge .sframe: {reason}");
        }
    };
    retire(placements, &inputs);
    let osec = &mut outsecs.secs[output];
    osec.align = 8;
    osec.size = plan.size();
    // No input is placed there any more, but a script must not take it for an empty section.
    osec.inputs.add_merged();
    Ok(Some(MetadataSection::new(output, plan)))
}

// Only look up the header for sections mapped to this output. Empty
// .sframe sections (including those emitted by GNU as 2.45) have no table.
#[inline(always)]
fn tables(
    file: usize,
    placements: impl Iterator<Item = (usize, Placement)>,
    output: OutputSectionId,
    size: impl Fn(usize) -> u64,
) -> impl Iterator<Item = InputSectionId> {
    placements
        .filter(move |(_, placement)| placement.out_sec.output_section() == Some(output))
        .filter(move |&(section, _)| size(section) != 0)
        .map(move |(section, _)| InputSectionId::from_usize_unchecked(file, section))
}

#[inline(always)]
fn retire(placements: &mut [Placements], inputs: &[InputSectionId]) {
    for input in inputs {
        let row = &mut placements[input.file().index()];
        let index = input.section().index();
        row.set(index, Placement { out_sec: DROPPED, ..row.at(index) });
    }
}
