use anyhow::Result;
use bald_layout_placement::Placements;
use bald_par::ParIteratorExt;
use rayon::prelude::*;

use bald_arithmetic::align_up_pow2 as align_up;
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_MERGE, SHF_STRINGS};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_merge_core::{MergeInputId, ScanSec};
use bald_layout_bin_merge_dedup::{
    PreDedupN, ShardDedup, expand_results, first_result, name_regions, ordered_starts, rebased,
};
use bald_layout_bin_merge_names::{MergeMetadata, MergeNameId};
use bald_layout_merge_types::{
    FragMap, LazyFrags, MergeFrag, MergeWritePlan, MergeWritePlanBuilder, OutputSection, OutputSectionId,
};
use bald_layout_placement::merge::MergeRows;
use bald_layout_script_types::OutSecs;
use bald_merge_starts::{FragStarts, StringTable};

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

/// Rebase every fragment of a table.
#[inline]
fn rebase_table<const SHARDS: usize>(par: &bald_par::Par, frags: &mut [MergeFrag], bases: &[u32; SHARDS]) {
    // One giant table (a link's .rodata.str) would otherwise run alone.
    par.iter_mut(frags).with_min_len(1 << 14).for_each(|row| rebase(row, bases));
}

/// The place of each name's shards: which name an output section has, and
/// the bases of the shards of each name.
struct ShardPlaces<const SHARDS: usize> {
    name_of_output: Vec<Option<MergeNameId>>,
    shard_base: Vec<[u64; SHARDS]>,
}

impl<const SHARDS: usize> ShardPlaces<SHARDS> {
    #[inline]
    fn bases(&self, outsec: OutputSectionId) -> [u32; SHARDS] {
        bases_in(&self.name_of_output, &self.shard_base, outsec)
    }
}

/// Rebase each table that is not `deferred`. `sections` has the merged input
/// that each table is of, and `sec_out` the output section of each input.
fn rebase_tables<const SHARDS: usize>(
    par: &bald_par::Par,
    tables: &mut [&mut [MergeFrag]],
    sections: &[MergeInputId],
    deferred: &[bool],
    sec_out: &[OutputSectionId],
    places: &ShardPlaces<SHARDS>,
) {
    par.iter_mut(tables).zip(sections).enumerate().for_each_par(|par, (table, (frags, &si))| {
        if !deferred[table] {
            rebase_table(par, frags, &places.bases(sec_out[si.index()]));
        }
    });
}

/// `rebase_tables` for tables that the caller gives away.
#[inline]
fn rebased_tables<'link, const SHARDS: usize>(
    par: &bald_par::Par,
    mut tables: Vec<&'link mut [MergeFrag]>,
    sections: &[MergeInputId],
    deferred: &[bool],
    sec_out: &[OutputSectionId],
    places: &ShardPlaces<SHARDS>,
) -> Vec<&'link mut [MergeFrag]> {
    rebase_tables(par, &mut tables, sections, deferred, sec_out, places);
    tables
}

/// Give the shards of every name their place in its output section, `osec_of`.
/// The first section that gets too large, if there is one. A partial link has
/// many sections, and the loops over them are faster in a function of their own.
#[inline(never)]
fn place_shards<const SHARDS: usize>(
    shards: &[ShardDedup<'_>],
    osec_of: &[OutputSectionId],
    sections: &mut [OutputSection],
    behind: &mut Vec<(OutputSectionId, u64, u64)>,
) -> std::result::Result<ShardPlaces<SHARDS>, usize> {
    // The fixed-size per-section array avoids a per-section allocation.
    let name_of_output = names_of_outputs(osec_of, sections.len());
    // By name: a partial link has far more sections than merged names.
    let mut shard_base = vec![[0u64; SHARDS]; osec_of.len()];
    match place_names(shards, &name_of_output, sections, &mut shard_base, behind) {
        Some(section) => Err(section),
        None => Ok(ShardPlaces { name_of_output, shard_base }),
    }
}

/// The size of the entries of a section, and whether they are strings.
type EntrySize = (u64, u64);

/// Whether GNU ld's default script stays in force beside `script`.
fn follows_default(script: Option<&bald_script_sections::Sections>) -> bool {
    script.is_some_and(|script| (script.default_precedes || script.insert().is_some()) && !script.lld)
}

/// Give each name its output section, in first-occurrence (command-line) order.
/// `by_default` asks for the sections of the default script.
fn name_sections(
    names: &[&[u8]],
    metadata: &[MergeMetadata],
    alignments: &[u64],
    by_default: bool,
    outsecs: &mut OutSecs,
) -> Vec<OutputSectionId> {
    // One check of the lengths instead of one for each name.
    let (metadata, alignments) = (&metadata[..names.len()], &alignments[..names.len()]);
    let mut sections = Vec::with_capacity(names.len());
    for name in 0..names.len() {
        let MergeMetadata { flags, kind, mbind } = metadata[name];
        let id = if mbind != 0 {
            bald_layout_mbind::merge_section(outsecs, names[name], flags, kind, mbind)
        } else if by_default {
            outsecs.get_default_sec(names[name], flags, kind)
        } else {
            outsecs.get_sec(names[name], flags, kind)
        };
        let section = &mut outsecs.secs[id.index()];
        section.flags |= flags & (SHF_ALLOC | SHF_EXECINSTR);
        section.align = section.align.max(alignments[name]);
        sections.push(id);
    }
    sections
}

/// The output section of each merge input. `sizes` gets the entry size that
/// all inputs of a name have, or zero if they differ.
fn input_sections(
    files: &[FileRef<'_>],
    inputs: &[InputSectionId],
    name_of: &[MergeNameId],
    osec_of: &[OutputSectionId],
    sizes: &mut [Option<EntrySize>],
) -> Vec<OutputSectionId> {
    let name_of = &name_of[..inputs.len()];
    let mut sections = vec![OutputSectionId::from_usize_unchecked(0); inputs.len()];
    for input in 0..inputs.len() {
        let name = name_of[input].index();
        let size = entry_size(files, inputs[input]);
        let known = sizes[name];
        sizes[name] = Some(match known {
            Some(old) if old != size => (0, 0),
            _ => size,
        });
        sections[input] = osec_of[name];
    }
    sections
}

#[inline]
fn entry_size(files: &[FileRef<'_>], input: InputSectionId) -> EntrySize {
    let section = &files[input.file().index()].sections[input.section().index()];
    (section.sh_entsize, section.sh_flags & (SHF_MERGE | SHF_STRINGS))
}

/// A section whose contents are all of one entry size says so.
fn store_entry_sizes(osec_of: &[OutputSectionId], sizes: &[Option<EntrySize>], sections: &mut [OutputSection]) {
    for name in 0..osec_of.len() {
        let known = sizes[name];
        let Some((size, flags)) = known else {
            continue;
        };
        let section = &mut sections[osec_of[name].index()];
        section.entsize = if section.size == 0 { size } else { 0 };
        section.flags &= !(SHF_MERGE | SHF_STRINGS);
        if section.entsize != 0 {
            section.flags |= flags;
        }
    }
}

/// The first name with a shard that is too large for the offsets of fragments.
fn oversized(shards: &[ShardDedup<'_>]) -> Option<usize> {
    shards.iter().find_map(|shard| shard.sizes.iter().position(|&size| size > u32::MAX as u64))
}

#[cold]
fn too_large(what: &str, name: &[u8]) -> anyhow::Error {
    bald_error::unsupported(format!("{what} {} is larger than 4 GiB", String::from_utf8_lossy(name)))
}

/// Take the ordinary contents out of the merged `.sdata` that GNU ld makes for
/// RISC-V, to put them behind the merged ones: the section, their size and its
/// alignment.
fn take_small_data(
    files: &[FileRef<'_>],
    naming: bald_layout_bin_names::OrphanNaming,
    osec_of: &[OutputSectionId],
    sections: &mut [OutputSection],
) -> Option<(OutputSectionId, u64, u64)> {
    let riscv = files.first().is_some_and(|file| file.e_machine == bald_elf_types::EM_RISCV);
    if !riscv || naming.lld || naming.replacing_script {
        return None;
    }
    let id = osec_of.iter().copied().find(|id| sections[id.index()].name.as_ref() == b".sdata")?;
    let section = &mut sections[id.index()];
    if section.size == 0 {
        return None;
    }
    let tail = (id, section.size, section.align);
    section.size = 0;
    Some(tail)
}

/// Put the contents of these sections, each with a size and an alignment,
/// behind the merged ones.
fn append_tails(
    small_data: Option<(OutputSectionId, u64, u64)>,
    behind: &[(OutputSectionId, u64, u64)],
    sections: &mut [OutputSection],
    placements: &mut [Placements],
) {
    if let Some((id, size, alignment)) = small_data {
        bald_layout_section_init::append_tail(sections, placements, id, size, alignment);
    }
    for &(id, size, alignment) in behind {
        bald_layout_section_init::append_tail(sections, placements, id, size, alignment);
    }
}

/// Preserve the workers' output-ordered streams for consecutive writes.
fn plan_writes<'link, const SHARDS: usize>(
    par: &bald_par::Par,
    shards: Vec<ShardDedup<'link>>,
    osec_of: &[OutputSectionId],
    places: &ShardPlaces<SHARDS>,
    sections: &[OutputSection],
) -> Result<MergeWritePlan<'link>> {
    let mut plan = MergeWritePlanBuilder::new(sections.len());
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
            let base = places.bases(outsec)[sh];
            streams.push((outsec, writes, base, sections[outsec.index()].size));
        }
    }
    plan.push_all_rebased(par, streams)?;
    Ok(plan.finish())
}

/// The tables of a giant link's debug strings, which are expanded from the
/// results of the fragments on first use.
struct DeferredTables<'a, 'link, const OFFSETS: usize> {
    scanned: &'a [ScanSec<'link, OFFSETS>],
    results: Vec<u32>,
    result_start: &'a [usize],
    deferred: &'a [bool],
    /// The output section of each input.
    sec_out: &'a [OutputSectionId],
    compact_merge_radix: bool,
}

/// Both access patterns read the same shard results in the order of
/// the input strings. Only a random lookup needs an index.
struct Strings<'link, const SHARDS: usize, const OFFSETS: usize> {
    storage: &'link LinkStorage,
    scan: ScanSec<'link, OFFSETS>,
    results: &'link [u32],
    bases: [u32; SHARDS],
    compact: bool,
    index: bald_par::Once<FragStarts<'link>>,
}

impl<'link, const SHARDS: usize, const OFFSETS: usize> StringTable<'link> for Strings<'link, SHARDS, OFFSETS> {
    fn index(&self) -> FragStarts<'link> {
        *self.index.get_or_init(|| ordered_starts(self.storage, self.scan, self.results, self.bases, self.compact))
    }

    fn visit(&self, visitor: &mut dyn FnMut(u32, u32) -> bool) {
        for entry in self.scan.in_order() {
            let fragment = rebased(entry, self.results[entry.record], self.bases);
            if !visitor(fragment.in_off, fragment.out_off) {
                break;
            }
        }
    }
}

/// The rebased tables, some of which are left for later.
fn deferred_tables<'link, const SHARDS: usize, const OFFSETS: usize>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    frag_tables: Vec<&'link mut [MergeFrag]>,
    frag_table_sections: &[MergeInputId],
    late: DeferredTables<'_, 'link, OFFSETS>,
    places: &ShardPlaces<SHARDS>,
) -> Vec<FinishedTable<'link>> {
    let DeferredTables { scanned, results, result_start, deferred, sec_out, compact_merge_radix } = late;
    let results: &'link [u32] = storage.retain(results);
    let finish_table = |(table, (frags, &si)): (usize, (&'link mut [MergeFrag], &MergeInputId))| {
        if deferred[table] {
            let bases = places.bases(sec_out[si.index()]);
            let scan = scanned[si.index()];
            let results = &results[result_start[table]..result_start[table + 1]];
            let first = first_result::<SHARDS, OFFSETS>(scan, results, bases);
            let finish = move || (&*expand_results::<SHARDS, OFFSETS>(storage, scan, results, bases), None);
            let strings =
                Strings { storage, scan, results, bases, compact: compact_merge_radix, index: bald_par::Once::new() };
            let lazy = LazyFrags::new(scan.frags.len(), first, finish).with_starts(strings);
            // SAFETY: the validated nonempty scan expands to scan.frags.len()
            // fragments. Metadata teardown does not read input.
            FinishedTable::Lazy(unsafe { storage.retain_borrowed(lazy) })
        } else {
            FinishedTable::Eager(frags)
        }
    };
    // Only a giant link's deferred tables have per-table work to spread.
    par.into_iter(frag_tables).zip(frag_table_sections).enumerate().map(finish_table).collect()
}

/// The rebased tables, which are all complete in an ordinary link.
fn finish_tables<'link, const SHARDS: usize, const OFFSETS: usize>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    frag_tables: Vec<&'link mut [MergeFrag]>,
    frag_table_sections: &[MergeInputId],
    late: DeferredTables<'_, 'link, OFFSETS>,
    places: &ShardPlaces<SHARDS>,
) -> Vec<FinishedTable<'link>> {
    if late.deferred.contains(&true) {
        return deferred_tables(par, storage, frag_tables, frag_table_sections, late, places);
    }
    frag_tables.into_iter().map(|frags| FinishedTable::Eager(frags)).collect()
}

pub fn finish_merge_dedup<'link, const SHARDS: usize, const OFFSETS: usize>(
    par: &bald_par::Par,
    pd: PreDedupN<'link, OFFSETS>,
    context: MergeDedupContext<'_, '_, 'link>,
    outsecs: &mut OutSecs,
    placements: &mut [Placements],
) -> Result<(MergeRows<'link>, bool, MergeWritePlan<'link>)> {
    let MergeDedupContext { storage, naming, files, gc_sections, script, merge_inputs } = context;
    const { assert!(OFFSETS == SHARDS + 1) }
    // The fragment offsets are u32, and so bound each shard.
    let large = if gc_sections { oversized(&pd.shards) } else { None };
    if let Some(name) = large {
        return Err(too_large("merged section", pd.names[name]));
    }
    let PreDedupN {
        scanned,
        names,
        name_meta,
        name_align,
        sec_ni,
        representatives,
        frag_tables,
        frag_table_of,
        frag_table_sections,
        results,
        result_start,
        deferred,
        shards,
        many_merge_frags,
        compact_merge_radix,
    } = pd;

    let osec_of = name_sections(&names, &name_meta, &name_align, follows_default(script), outsecs);
    let mut entry_sizes = vec![None; names.len()];
    let sec_out = input_sections(files, &merge_inputs, &sec_ni, &osec_of, &mut entry_sizes);
    store_entry_sizes(&osec_of, &entry_sizes, &mut outsecs.secs);
    let small_tail = take_small_data(files, naming, &osec_of, &mut outsecs.secs);

    // Lay the shard regions end to end within each output section.
    let mut behind = Vec::new();
    let places = match place_shards::<SHARDS>(&shards, &osec_of, &mut outsecs.secs, &mut behind) {
        Ok(places) => places,
        Err(section) => return Err(too_large("merged output section", &outsecs.secs[section].name)),
    };

    append_tails(small_tail, &behind, &mut outsecs.secs, placements);
    let merge_writes = plan_writes(par, shards, &osec_of, &places, &outsecs.secs)?;

    // Rebase each ordinary table's shard-local offsets in place. A giant
    // link's deferred (debug-string) tables are instead expanded from their
    // scan-order results on first use: relocation apply, in the parallel
    // write, rather than this barrier.
    let frag_tables = rebased_tables(par, frag_tables, &frag_table_sections, &deferred, &sec_out, &places);
    let late = DeferredTables {
        scanned: &scanned,
        results,
        result_start: &result_start,
        deferred: &deferred,
        sec_out: &sec_out,
        compact_merge_radix,
    };
    let tables = finish_tables::<SHARDS, OFFSETS>(par, storage, frag_tables, &frag_table_sections, late, &places);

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
    Ok((merge, many_merge_frags, merge_writes))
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

/// The sequential reader can stop early, restart and visit long
/// fragments and duplicates without forcing the index.
#[test]
fn string_visits_and_indexed_lookups_agree() {
    use bald_layout_bin_merge_core::{DEDUP_OWNED, FragScan, LongFrag, order_entry};

    let storage = LinkStorage::new();
    let scan = ScanSec {
        frags: &[FragScan::new(0, 0, 4, 4000), FragScan::new(1, 0, 0, 4), FragScan::new(1, 0, 4004, 4)],
        offsets: &[0, 1, 3],
        order: &[order_entry(1, 4), order_entry(0, 4000), order_entry(1, 4)],
        long: &[LongFrag { in_off: 4, len: 4000 }],
    };
    let strings = Strings {
        storage: &storage,
        scan,
        results: &[DEDUP_OWNED | 5, DEDUP_OWNED | 8, 8],
        bases: [0, 4100],
        compact: true,
        index: bald_par::Once::new(),
    };
    let mut seen = Vec::new();
    strings.visit(&mut |input, output| {
        seen.push((input, output));
        seen.len() < 2
    });
    assert_eq!(seen, [(0, 4108), (4, 5)]);
    seen.clear();
    strings.visit(&mut |input, output| {
        seen.push((input, output));
        true
    });
    assert_eq!(seen, [(0, 4108), (4, 5), (4004, 4108)]);
    assert!(strings.index.get().is_none());
    let index = strings.index();
    for (input, output) in seen {
        assert_eq!(index.map_offset(u64::from(input)), Some(u64::from(output)));
    }
}
