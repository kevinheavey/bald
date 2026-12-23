use crate::flags::Elements;
use bald_elf_types::SHF_MERGE;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_chunks::SecClass;
use bald_layout_bin_classify::FileBin;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Deletions;

/// Give outputs the element metadata their contributors agree on, as the
/// serial binning does. Only for links that place an `SHF_MERGE` section
/// without merging it, and only outputs with one are visited.
#[cold]
pub fn keep(
    files: &[FileRef<'_>],
    file_bins: &[&mut FileBin<'_>],
    chunk_places: &[&mut [(OutputSectionId, u64)]],
    outputs: &mut [OutputSection],
    deletions: &Deletions,
) {
    let mut elements: Vec<Option<Elements>> = vec![None; outputs.len()];
    for (bin, places) in file_bins.iter().zip(chunk_places) {
        for (chunk, (output, _)) in bin.chunks.as_slice().iter().zip(places.iter()) {
            if chunk.wx & SHF_MERGE != 0 {
                elements[output.index()] = Some(Elements::default());
            }
        }
    }
    for (fi, (bin, places)) in file_bins.iter().zip(chunk_places).enumerate() {
        if places.iter().all(|(output, _)| elements[output.index()].is_none()) {
            continue;
        }
        let object = files[fi];
        let mut visit = |section: usize| {
            if let SecClass::Normal { chunk, .. } = bin.classes[section].get()
                && let Some(elements) = &mut elements[places[chunk.index()].0.index()]
            {
                let header = &object.sections[section];
                let deleted = deletions.total(InputSectionId::from_usize_unchecked(fi, section));
                let size = object.section_geometry(section).0 - deleted;
                elements.add(header.sh_flags, header.sh_entsize, size);
            }
        };
        match bin.active_secs {
            Some(active) => active.iter().for_each(|(section, _)| visit(section)),
            None => (0..bin.classes.len()).for_each(visit),
        }
    }
    for (output, elements) in outputs.iter_mut().zip(elements) {
        if let Some(elements) = elements {
            output.flags |= elements.flags;
            output.entsize = elements.entsize;
        }
    }
}
