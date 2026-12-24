use anyhow::Result;
use bald_par::ParIteratorExt;
use rayon::prelude::*;

use bald_arithmetic::align_up_pow2 as align_up;
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_merge_core::MergeInputId;
use bald_layout_bin_merge_dedup::{PreDedupN, ShardDedup, expand_results, first_result, name_regions, ordered_starts};
use bald_layout_bin_merge_names::MergeNameId;
use bald_layout_merge_types::{
    FragMap, LazyFrags, MergeFrag, MergeWritePlan, MergeWritePlanBuilder, OutputSection, OutputSectionId,
};
use bald_layout_placement::{Placement, merge::MergeRows};
use bald_layout_script_types::OutSecs;

pub struct MergeDedupContext<'a, 'opts, 'link> {
    pub naming: bald_layout_bin_names::OrphanNaming,
    pub storage: &'link LinkStorage,
    pub files: &'a [FileRef<'link>],
    pub gc_sections: bool,
    pub script: Option<&'opts bald_script_sections::Sections>,
    pub merge_inputs: Vec<InputSectionId>,
}

/// A fragment table whose offsets include their shard's base, or will.
#[derive(Clone, Copy)]
enum FinishedTable<'link> {
    Eager(&'link [MergeFrag]),
    Lazy(&'link LazyFrags<'link>),
}

/// Put the regions of one name's shards one after another from `size` on.
/// Each has a length and an alignment. An empty one gets no place.
pub fn lay_shards<const SHARDS: usize>(mut size: u64, regions: [(u64, u64); SHARDS]) -> ([u64; SHARDS], u64) {
    let mut bases = [0; SHARDS];
    for shard in 0..SHARDS {
        let (length, alignment) = regions[shard];
        if length > 0 {
            bases[shard] = align_up(size, alignment.max(1));
            size = bases[shard] + length;
        }
    }
    (bases, size)
}

/// The place of a name's shards in an output section with `ordinary` bytes of
/// other contents, the size with them, and whether the others go behind them.
/// `None` past 4 GiB. Fragment offsets have 32 bits, but others may have any size.
#[inline]
fn place_name<const SHARDS: usize>(ordinary: u64, regions: [(u64, u64); SHARDS]) -> Option<([u64; SHARDS], u64, bool)> {
    let (bases, size) = lay_shards(ordinary, regions);
    if size <= u32::MAX as u64 {
        return Some((bases, size, false));
    }
    if ordinary == 0 {
        return None;
    }
    let (bases, size) = lay_shards(0, regions);
    if size <= u32::MAX as u64 { Some((bases, size, true)) } else { None }
}

/// `place_name` for every name, in the order of the output sections. The first
/// section that is too large, if there is one. `behind` gets the ordinary
/// contents that go behind the shards: their section, size and alignment.
fn place_names<const SHARDS: usize>(
    shards: &[ShardDedup<'_>],
    name_of_output: &[Option<MergeNameId>],
    sections: &mut [OutputSection],
    shard_base: &mut [[u64; SHARDS]],
    behind: &mut Vec<(OutputSectionId, u64, u64)>,
) -> Option<usize> {
    for index in 0..name_of_output.len() {
        let name = name_of_output[index];
        let Some(name) = name else {
            continue;
        };
        let ordinary = sections[index].size;
        let Some((bases, size, others_behind)) = place_name(ordinary, name_regions(shards, name.index())) else {
            return Some(index);
        };
        shard_base[name.index()] = bases;
        sections[index].size = size;
        if others_behind {
            behind.push((OutputSectionId::from_usize_unchecked(index), ordinary, sections[index].align));
        }
    }
    None
}

/// The merged name in each of `sections` output sections, given the section of each name.
#[inline]
fn names_of_outputs(osec_of: &[OutputSectionId], sections: usize) -> Vec<Option<MergeNameId>> {
    let mut names = vec![None; sections];
    for name in 0..osec_of.len() {
        names[osec_of[name].index()] = Some(MergeNameId::from_usize_unchecked(name));
    }
    names
}

/// The bases of the shards in an output section, given those of each name.
#[inline]
fn bases_in<const SHARDS: usize>(
    name_of_output: &[Option<MergeNameId>],
    shard_base: &[[u64; SHARDS]],
    outsec: OutputSectionId,
) -> [u32; SHARDS] {
    let name = name_of_output[outsec.index()];
    let Some(name) = name else {
        return [0; SHARDS];
    };
    let bases = &shard_base[name.index()];
    std::array::from_fn(|shard| bases[shard] as u32)
}

/// Move a shard's fragment to the place of the shard.
#[inline(always)]
pub fn rebase<const SHARDS: usize>(row: &mut MergeFrag, bases: &[u32; SHARDS]) {
    row.out_off += bases[usize::from(row.shard)];
}

pub fn finish_merge_dedup<'link, const SHARDS: usize, const OFFSETS: usize>(
    par: &bald_par::Par,
    pd: PreDedupN<'link, OFFSETS>,
    context: MergeDedupContext<'_, '_, 'link>,
    outsecs: &mut OutSecs,
    placements: &mut [&'link mut [Placement]],
) -> Result<(MergeRows<'link>, bool, MergeWritePlan<'link>)> {
    let MergeDedupContext { storage, naming, files, gc_sections, script, merge_inputs } = context;
    const { assert!(OFFSETS == SHARDS + 1) }
    // The fragment offsets are u32, and so bound each shard.
    if gc_sections {
        for shard in &pd.shards {
            for (ni, &size) in shard.sizes.iter().enumerate() {
                if size > u32::MAX as u64 {
                    return Err(bald_error::unsupported(format!(
                        "merged section {} is larger than 4 GiB",
                        String::from_utf8_lossy(pd.names[ni])
                    )));
                }
            }
        }
    }
    let PreDedupN {
        scanned,
        names,
        name_meta,
        name_align,
        sec_ni,
        representatives,
        mut frag_tables,
        frag_table_of,
        frag_table_sections,
        results,
        result_start,
        deferred,
        shards,
        many_merge_frags,
        compact_merge_radix,
    } = pd;

    // Intern the canonical output names in first-occurrence (command-line)
    // order.
    let mut osec_of: Vec<OutputSectionId> = Vec::with_capacity(names.len());
    for (ni, &nm) in names.iter().enumerate() {
        let meta = name_meta[ni];
        let (fl, ty) = (meta.flags, meta.kind);
        let idx = if meta.mbind == 0 {
            if script.is_some_and(|s| (s.default_precedes || s.insert().is_some()) && !s.lld) {
                outsecs.get_default_sec(nm, fl, ty)
            } else {
                outsecs.get_sec(nm, fl, ty)
            }
        } else {
            bald_layout_mbind::merge_section(outsecs, nm, fl, ty, meta.mbind)
        };
        outsecs.secs[idx].flags |= fl & (SHF_ALLOC | SHF_EXECINSTR);
        outsecs.secs[idx].align = outsecs.secs[idx].align.max(name_align[ni]);
        osec_of.push(idx);
    }
    let mut entry_sizes = vec![None; names.len()];
    let sec_out: Vec<OutputSectionId> = sec_ni
        .iter()
        .zip(&merge_inputs)
        .map(|(&name, input)| {
            let id = osec_of[name.index()];
            {
                let sh = &files[input.file().index()].sections[input.section().index()];
                let metadata = (sh.sh_entsize, sh.sh_flags & (bald_elf_types::SHF_MERGE | bald_elf_types::SHF_STRINGS));
                let size = &mut entry_sizes[name.index()];
                *size = Some(match *size {
                    None => metadata,
                    Some(old) if old == metadata => old,
                    _ => (0, 0),
                });
            }
            id
        })
        .collect();
    for (id, size) in osec_of.iter().zip(entry_sizes) {
        if let Some((size, flags)) = size {
            let section = &mut outsecs.secs[*id];
            section.entsize = if section.size == 0 { size } else { 0 };
            section.flags &= !(bald_elf_types::SHF_MERGE | bald_elf_types::SHF_STRINGS);
            if section.entsize != 0 {
                section.flags |= flags;
            }
        }
    }
    let small_tail = (!naming.lld
        && !naming.replacing_script
        && files.first().is_some_and(|file| file.e_machine == bald_elf_types::EM_RISCV))
    .then(|| osec_of.iter().copied().find(|&id| outsecs.secs[id].name.as_ref() == b".sdata"))
    .flatten()
    .filter(|&id| outsecs.secs[id].size > 0)
    .map(|id| {
        let section = &mut outsecs.secs[id];
        let tail = (id, section.size, section.align);
        section.size = 0;
        tail
    });
    let noutsec = outsecs.secs.len();

    // Lay the shard regions end to end within each output section. The
    // fixed-size per-section array avoids a per-section allocation.
    let name_of_output = names_of_outputs(&osec_of, noutsec);
    // By name: a partial link has far more sections than merged names.
    let mut shard_base = vec![[0u64; SHARDS]; names.len()];
    let mut behind = Vec::new();
    if let Some(osec) = place_names(&shards, &name_of_output, &mut outsecs.secs, &mut shard_base, &mut behind) {
        return Err(bald_error::unsupported(format!(
            "merged output section {} is larger than 4 GiB",
            String::from_utf8_lossy(&outsecs.secs[osec].name)
        )));
    }

    let shard_bases = |outsec| bases_in(&name_of_output, &shard_base, outsec);

    for (id, size, alignment) in small_tail.into_iter().chain(behind) {
        bald_layout_section_init::append_tail(&mut outsecs.secs, placements, id, size, alignment);
    }
    // Preserve the workers' output-ordered streams for consecutive writes.
    let mut merge_writes = MergeWritePlanBuilder::new(noutsec);
    let mut streams = Vec::new();
    for (sh, shard) in shards.into_iter().enumerate() {
        let Some(by_name) = shard.writes else {
            continue;
        };
        for (ni, writes) in by_name.into_iter().enumerate() {
            if writes.is_empty() {
                continue;
            }
            let outsec = osec_of[ni];
            let base = shard_bases(outsec)[sh];
            streams.push((outsec, writes, base, outsecs.secs[outsec].size));
        }
    }
    merge_writes.push_all_rebased(par, streams)?;

    // Rebase each ordinary table's shard-local offsets in place. A giant
    // link's deferred (debug-string) tables are instead expanded from their
    // scan-order results on first use: relocation apply, in the parallel
    // write, rather than this barrier.
    par.iter_mut(&mut frag_tables).zip(&frag_table_sections).enumerate().for_each_par(|par, (table, (frags, &si))| {
        if deferred[table] {
            return;
        }
        let bases = shard_bases(sec_out[si.index()]);
        // One giant table (a link's .rodata.str) would otherwise run alone.
        par.iter_mut(&mut **frags).with_min_len(1 << 14).for_each(|row| rebase(row, &bases));
    });
    let results: Option<&'link [u32]> = (deferred.iter().any(|&d| d)).then(|| &storage.retain(results)[..]);
    let finish_table = |(table, (frags, &si)): (usize, (&'link mut [MergeFrag], &MergeInputId))| {
        let Some(results) = results.filter(|_| deferred[table]) else {
            return FinishedTable::Eager(frags);
        };
        let bases = shard_bases(sec_out[si.index()]);
        let scan = scanned[si.index()];
        let results = &results[result_start[table]..result_start[table + 1]];
        let first = first_result::<SHARDS, OFFSETS>(scan, results, bases);
        let finish = move || (&*expand_results::<SHARDS, OFFSETS>(storage, scan, results, bases), None);
        let lazy = LazyFrags::new(scan.frags.len(), first, finish)
            .with_starts(move || ordered_starts::<SHARDS, OFFSETS>(storage, scan, results, bases, compact_merge_radix));
        // SAFETY: the validated nonempty scan expands to scan.frags.len()
        // fragments. Metadata teardown does not read input.
        FinishedTable::Lazy(unsafe { storage.retain_borrowed(lazy) })
    };
    // Only a giant link's deferred tables have per-table work to spread.
    let tables: Vec<FinishedTable<'link>> = if results.is_some() {
        par.into_iter(frag_tables).zip(&frag_table_sections).enumerate().map(finish_table).collect()
    } else {
        frag_tables.into_iter().zip(&frag_table_sections).enumerate().map(finish_table).collect()
    };

    // Rebuild only GC-remapped names; wholly-live streams are already retained.
    assert_eq!(merge_inputs.len(), representatives.len());
    let merge = MergeRows::from_assigned(merge_inputs, placements, |si| {
        let rep = representatives[si];
        debug_assert_eq!(sec_out[si], sec_out[rep.index()]);
        let owner = rep.index() == si;
        match tables[frag_table_of[si].index()] {
            FinishedTable::Eager(frags) if owner => FragMap::new(storage, sec_out[si], frags, compact_merge_radix),
            FinishedTable::Eager(frags) => FragMap::alias(storage, sec_out[si], frags, compact_merge_radix),
            FinishedTable::Lazy(frags) => FragMap::lazy(storage, sec_out[si], frags, compact_merge_radix, owner),
        }
    });
    Ok((merge, many_merge_frags, merge_writes.finish()))
}

#[cfg(test)]
mod tests {
    use super::{MergeNameId, OutputSectionId, bases_in, lay_shards, names_of_outputs, place_name};

    #[test]
    fn regions_follow_each_other_and_empty_ones_take_no_room() {
        let regions = [(5, 1), (0, 64), (3, 8), (7, 0)];
        assert_eq!(lay_shards(10, regions), ([10, 0, 16, 19], 26));
        assert_eq!(lay_shards(10, [(0, 16); 3]), ([0; 3], 10));
    }

    #[test]
    fn other_contents_go_behind_shards_that_would_pass_4_gib() {
        let four_gib = 1 << 32;
        assert_eq!(place_name(10, [(5, 1), (3, 8)]), Some(([10, 16], 19, false)));
        assert_eq!(place_name(four_gib, [(5, 1), (3, 8)]), Some(([0, 8], 11, true)));
        assert_eq!(place_name(four_gib - 1, [(0, 1)]), Some(([0], four_gib - 1, false)));
        assert_eq!(place_name(0, [(four_gib, 1)]), None);
        assert_eq!(place_name(7, [(four_gib, 1)]), None);
    }

    #[test]
    fn a_table_gets_the_bases_of_the_name_in_its_output_section() {
        let sections = [2, 0].map(OutputSectionId::from_usize_unchecked);
        let names = names_of_outputs(&sections, 3);
        assert_eq!(names.iter().map(|name| name.map(MergeNameId::index)).collect::<Vec<_>>(), [Some(1), None, Some(0)]);
        let bases = [0, 1, 2].map(|id| bases_in(&names, &[[1, 2], [3, 4]], OutputSectionId::from_usize_unchecked(id)));
        assert_eq!(bases, [[3, 4], [0, 0], [1, 2]]);
    }
}
