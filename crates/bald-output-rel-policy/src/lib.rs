#![forbid(clippy::pub_use)]
use anyhow::Result;
use bald_error::implementation::message;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_types::Bin;
use bald_layout_placement::{DROPPED, Deletions, MERGE_SEC};
use bald_output_rel_metadata::symbol_bounds::add_u64;

pub fn validate(files: &[FileRef<'_>], bin: &Bin<'_>, deletions: &Deletions) -> Result<()> {
    let placements = &bin.placements;
    let outsecs = &bin.outsecs.secs;
    if placements.len() != files.len() {
        return Err(message(format!(
            "relocatable plan has {} input files but {} placement tables",
            files.len(),
            placements.len()
        )));
    }
    for (file_index, (object, object_placements)) in files.iter().zip(placements).enumerate() {
        if object_placements.len() != object.sections.len() {
            return Err(message(format!(
                "{}: relocatable plan has {} sections but {} placements",
                object.name,
                object.sections.len(),
                object_placements.len()
            )));
        }
        for (section_index, placement) in object_placements.iter().enumerate() {
            if placement.out_sec == DROPPED {
                continue;
            }
            if placement.out_sec == MERGE_SEC {
                let map = bin
                    .merge
                    .get(placement.merge_map().index())
                    .ok_or_else(|| message("missing partial merge map".to_owned()))?;
                if map.outsec.index() >= outsecs.len() {
                    return Err(message("partial merge map references a missing output section".to_owned()));
                }
                continue;
            }
            let output_index = placement.out_sec.output_index();
            let Some(output_section) = outsecs.get(output_index) else {
                return Err(message(format!(
                    "{}: section {section_index} in input {file_index} references missing output section {output_index}",
                    object.name,
                )));
            };
            // A compressed input's placement holds its decompressed bytes.
            let placement_end = add_u64(
                placement.offset,
                object.section_geometry(section_index).0
                    - deletions.total(InputSectionId::from_usize_unchecked(file_index, section_index)),
                "input-section placement",
            )?;
            if placement_end > output_section.size {
                return Err(message(format!(
                    "{}: section {section_index} ends at {placement_end:#x}, past output section {} size {:#x}",
                    object.name,
                    String::from_utf8_lossy(&output_section.name),
                    output_section.size
                )));
            }
        }
    }
    Ok(())
}

/// Empty when no retain list was requested, so the ordinary path allocates nothing.
pub fn retained_globals(
    files: &[FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    bin: &Bin<'_>,
    deletions: &Deletions,
    names: Option<&rustc_hash::FxHashSet<&[u8]>>,
    groups: &[Vec<bald_input_types::SectionId>],
) -> Result<Vec<bool>> {
    let Some(names) = names else {
        return Ok(Vec::new());
    };
    let mut keep = bald_output_rel_metadata::needed_globals(files, resolution, bin, deletions)?;
    for (index, global) in resolution.globals.iter().enumerate() {
        keep[index] |= names.contains(global.name());
    }
    for (file, object) in files.iter().enumerate() {
        for group in &groups[file] {
            let symbol = object.sections[group.index()].sh_info as usize;
            if let Some(global) =
                symbol.checked_sub(object.first_global).and_then(|i| resolution.file_globals[file].get(i))
            {
                keep[global.index()] = true;
            }
        }
    }
    Ok(keep)
}

/// Group membership is a set; retain first occurrence order for tool readers.
#[inline]
pub fn dedup_group_members<T: Copy + Ord + std::hash::Hash>(members: &mut Vec<T>) {
    if members.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    dedup_unordered(members);
}
#[cold]
#[inline(never)]
fn dedup_unordered<T: Copy + Ord + std::hash::Hash>(members: &mut Vec<T>) {
    if members.windows(2).all(|pair| pair[0] <= pair[1]) {
        members.dedup();
    } else {
        let mut seen = rustc_hash::FxHashSet::with_capacity_and_hasher(members.len(), Default::default());
        members.retain(|&member| seen.insert(member));
    }
}

/// Order each output section's relocations by offset. They are gathered one
/// input section at a time (`runs`: output section, input offset there,
/// first record), so a script placing inputs out of file order leaves the
/// table unsorted (GNU ld PR 29259). Whole runs move, keeping each input's
/// own record order (MIPS HI16/LO16 and other pairs depend on it); with
/// alignment padding records interleaved, every record is sorted instead.
pub fn order(out_relas: &mut [Vec<bald_elf_abi::Rela>], runs: &[(usize, u64, usize)], padding: bool) {
    if padding {
        out_relas.iter_mut().for_each(|records| records.sort_by_key(|record| record.r_offset));
        return;
    }
    let mut last = vec![0u64; out_relas.len()];
    let mut unsorted = Vec::new();
    for &(section, offset, _) in runs {
        if offset < last[section] && !unsorted.contains(&section) {
            unsorted.push(section);
        }
        last[section] = last[section].max(offset);
    }
    for section in unsorted {
        let records = std::mem::take(&mut out_relas[section]);
        let mut spans: Vec<(u64, usize, usize)> = Vec::new();
        let starts: Vec<_> = runs.iter().filter(|run| run.0 == section).map(|run| (run.1, run.2)).collect();
        for (index, &(offset, start)) in starts.iter().enumerate() {
            let end = starts.get(index + 1).map_or(records.len(), |next| next.1);
            spans.push((offset, start, end));
        }
        spans.sort_by_key(|span| span.0);
        let mut sorted = Vec::with_capacity(records.len());
        sorted.extend_from_slice(&records[..starts.first().map_or(records.len(), |first| first.1)]);
        for (_, start, end) in spans {
            sorted.extend_from_slice(&records[start..end]);
        }
        out_relas[section] = sorted;
    }
}
