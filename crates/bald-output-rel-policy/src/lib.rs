#![forbid(clippy::pub_use)]
use anyhow::{Context, Result};
use bald_elf_abi::Rela;
use bald_error::implementation::message;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_types::Bin;
use bald_layout_placement::{DROPPED, Deletions, MERGE_SEC, Placement};
use bald_output_rel_metadata::symbol_bounds::add_u64;
use bald_par::Par;
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};

pub fn validate(par: &Par, files: &[FileRef<'_>], bin: &Bin<'_>, deletions: &Deletions) -> Result<()> {
    let placements = &bin.placements;
    let outsecs = &bin.outsecs.secs;
    if placements.len() != files.len() {
        return Err(message(format!(
            "relocatable plan has {} input files but {} placement tables",
            files.len(),
            placements.len()
        )));
    }
    let check = |(file_index, (object, object_placements)): (usize, (&FileRef<'_>, &&mut [Placement]))| {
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
        Ok(())
    };
    let checked: Vec<Result<()>> =
        par.iter(files).zip(par.iter(placements)).enumerate().with_max_len(8).map(check).collect();
    checked.into_iter().collect()
}

/// Empty when no retain list was requested, so the ordinary path allocates nothing.
pub fn retained_globals<'groups>(
    files: &[FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    bin: &Bin<'_>,
    deletions: &Deletions,
    names: Option<&rustc_hash::FxHashSet<&[u8]>>,
    surviving_groups: impl Fn(usize) -> &'groups [bald_input_types::SectionId],
) -> Result<Vec<bool>> {
    let Some(names) = names else {
        return Ok(Vec::new());
    };
    let mut keep = bald_output_rel_metadata::needed_globals(files, resolution, bin, deletions)?;
    for (index, global) in resolution.globals.iter().enumerate() {
        keep[index] |= names.contains(global.name());
    }
    for (file, object) in files.iter().enumerate() {
        for group in surviving_groups(file) {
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

pub type Tombstone = (usize, u64, u32, u64);

pub enum Destination<'a> {
    Append(&'a mut Vec<Rela>),
    Slice(&'a mut [Rela]),
}

impl Destination<'_> {
    #[inline]
    pub fn push(&mut self, rela: Rela) {
        match self {
            Self::Append(records) => records.push(rela),
            Self::Slice(rest) => *rest.split_off_first_mut().expect("too many partial relocations") = rela,
        }
    }
}

pub struct Relocations {
    pub records: Vec<Vec<Rela>>,
    pub tombstones: Vec<Tombstone>,
}

const RECORD_CACHE_LIMIT: usize = 1024;

/// Check the total across all inputs before opening the per-record store.
/// A hit saves just the final arithmetic after remapping. Even one worker
/// spends more on the cache than it saves at 1,024 records. The store also
/// serializes large independent rewrites. Counting requires no CREL decode.
pub fn cache_relocation_records(files: &[FileRef<'_>]) -> bool {
    let counts = files.iter().flat_map(|file| (0..file.sections.len()).map(|i| file.relocation_count(i)));
    small_tables(counts)
}

fn small_tables(mut counts: impl Iterator<Item = usize>) -> bool {
    let mut left = RECORD_CACHE_LIMIT;
    counts.all(|count| {
        left = left.saturating_sub(count);
        left != 0
    })
}

/// Each input section contributes one run. When its count is already known,
/// give the writer a disjoint slice at the run's final position. Keep the
/// input order of errors and tombstones regardless of the finish order.
/// `emit` leaves out exactly the records that `deletions` erases.
pub fn rewrite(
    par: &Par,
    files: &[FileRef<'_>],
    bin: &Bin<'_>,
    alignment_padding: &[bald_elf_partial_align::Padding],
    deletions: &Deletions,
    independent: bool,
    emit: impl Fn(usize, usize, u64, &mut Destination<'_>, &mut Vec<Tombstone>) -> Result<()> + Sync,
) -> Result<Relocations> {
    let mut tables = vec![Vec::new(); bin.outsecs.secs.len()];
    for padding in alignment_padding {
        let placement = bin.placements[padding.input.file().index()][padding.input.section().index()];
        tables[placement.out_sec.output_index()].push(Rela {
            r_offset: placement
                .offset
                .checked_sub(padding.bytes)
                .context("partial alignment padding precedes section")?,
            r_info: u64::from(padding.relocation),
            r_addend: i64::try_from(padding.bytes)?,
        });
    }
    let noload: rustc_hash::FxHashSet<_> = bin.script_plans.iter().filter(|p| p.noload()).map(|p| p.out_sec).collect();
    let inputs: Vec<_> = (par.iter(&bin.placements).enumerate())
        .flat_map_iter(|(fi, placements)| {
            let noload = &noload;
            // A PPC32 .got2-relative addend moves with its input .got2.
            let obj = files[fi];
            let got2 = if obj.e_machine == bald_elf_types::EM_PPC {
                obj.sections
                    .iter()
                    .position(|section| obj.section_name(section) == b".got2")
                    .and_then(|index| placements.get(index))
                    .filter(|placement| placement.out_sec != DROPPED)
                    .map_or(0, |placement| placement.offset)
            } else {
                0
            };
            placements.iter().enumerate().filter_map(move |(shndx, p)| {
                if matches!(p.out_sec, DROPPED | MERGE_SEC)
                    || p.out_sec.output_section().is_some_and(|s| noload.contains(&s))
                {
                    return None;
                }
                Some((fi, shndx, p.out_sec.output_index(), p.offset, got2))
            })
        })
        .collect();
    let mut runs = Vec::with_capacity(inputs.len());
    let mut tombstones = Vec::new();
    let mut count = 0;
    let parallel = independent
        && alignment_padding.is_empty()
        && rayon::current_num_threads() > 1
        && inputs.iter().any(|&(fi, shndx, _, _, _)| {
            count += files[fi].relocation_count(shndx);
            count >= 64 << 10
        });
    // Deferred CREL tables are decoded here and can fail: the serial path
    // then reports the first error in input order.
    let kept: Option<Vec<usize>> = parallel
        .then(|| {
            (par.iter(&inputs))
                .map(|&(fi, shndx, _, _, _)| {
                    let records = files[fi].relas_for(shndx).ok()?;
                    Some(match deletions.section(InputSectionId::from_usize_unchecked(fi, shndx)) {
                        Some(ranges) => records.iter().filter(|record| !ranges.erased(record.r_offset)).count(),
                        None => records.len(),
                    })
                })
                .collect::<Option<_>>()
        })
        .flatten();
    if let Some(kept) = kept {
        let count_kept: usize = kept.iter().sum();
        let mut lengths = vec![0; tables.len()];
        for (&(_, _, section, offset, _), &len) in inputs.iter().zip(&kept) {
            runs.push((section, offset, lengths[section]));
            lengths[section] += len;
        }
        let mut tails: Vec<_> = (par.iter_mut(&mut tables).zip(par.iter(&lengths)))
            .map(|(table, &len)| {
                debug_assert!(table.is_empty());
                *table = bytemuck::allocation::zeroed_vec(len);
                table.as_mut_slice()
            })
            .collect();
        // Batches of about as many records each, so that no worker ends on a
        // run of long tables; short runs share one ordered result.
        let limit = (count_kept / (16 * rayon::current_num_threads())).clamp(1 << 10, 1 << 16);
        let mut batches: Vec<Vec<_>> = Vec::new();
        let mut room = 0;
        for (&(fi, shndx, section, _, got2), &len) in inputs.iter().zip(&kept) {
            if len == 0 {
                continue;
            }
            if room == 0 {
                batches.push(Vec::new());
                room = limit;
            }
            room = room.saturating_sub(len);
            let slots = tails[section].split_off_mut(..len).unwrap();
            batches.last_mut().unwrap().push((fi, shndx, got2, slots));
        }
        let results: Vec<_> = (par.into_iter(batches).with_max_len(1))
            .map(|jobs| -> Result<_> {
                let mut found = Vec::new();
                for (fi, shndx, got2, slots) in jobs {
                    let mut dst = Destination::Slice(slots);
                    emit(fi, shndx, got2, &mut dst, &mut found)?;
                    assert!(matches!(dst, Destination::Slice([])));
                }
                Ok(found)
            })
            .collect();
        tombstones = bald_parallel_write::par_flatten(par, results.into_iter().collect::<Result<_>>()?);
    } else {
        for (fi, shndx, section, offset, got2) in inputs {
            let table = &mut tables[section];
            runs.push((section, offset, table.len()));
            emit(fi, shndx, got2, &mut Destination::Append(table), &mut tombstones)?;
        }
    }
    order(&mut tables, &runs, !alignment_padding.is_empty());
    Ok(Relocations { records: tables, tombstones })
}

#[cfg(test)]
mod tests {
    use super::{RECORD_CACHE_LIMIT, small_tables};

    #[test]
    fn record_cache_limits_the_sum_and_stops_at_the_cutoff() {
        let limit = RECORD_CACHE_LIMIT;
        assert!(small_tables(std::iter::empty()));
        assert!(small_tables([0, limit - 2, 1, 0].into_iter()));
        assert!(!small_tables([limit].into_iter()));
        assert!(!small_tables([1, usize::MAX].into_iter()));
        let later = std::iter::from_fn(|| panic!("counted past the cutoff"));
        assert!(!small_tables([1, limit - 1].into_iter().chain(later)));
    }
}
