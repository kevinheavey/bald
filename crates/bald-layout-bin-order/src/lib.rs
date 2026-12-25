pub mod ppc64;

use anyhow::{Context, Result, anyhow, ensure};
use bald_binary_read::FixedRecord;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_arithmetic::offsets;
use bald_call_graph_types::NamedCallGraphEdge;
use bald_elf_types::{SHT_CREL, SHT_LLVM_CALL_GRAPH_PROFILE, SHT_REL, SHT_RELA};
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{Deletions, Placement};
use bald_par::Par;
use bald_resolve_types::Resolution;
use rayon::prelude::*;

/// ICF endpoints used by explicitly requested ordering passes.
pub fn folded_sections(folds: &[bald_input_types::SectionFold]) -> FxHashMap<InputSectionId, InputSectionId> {
    folds.iter().map(|fold| (fold.removed(), fold.representative())).collect()
}

enum PlacementOrder {
    First,
    Last,
    Arrays,
}

/// Move the sections in `wanted` to the front of their output sections, in
/// the order given, leaving everything else where it was. Both
/// `--symbol-ordering-file` and the call-graph sort end here: they differ
/// only in how the list is arrived at.
pub fn place_first(
    par: &Par,
    wanted: &[InputSectionId],
    files: &[FileRef],
    deletions: &Deletions,
    placements: &mut [&mut [Placement]],
    outsecs: &mut [OutputSection],
    incremental: bool,
) -> Result<()> {
    place(par, wanted, PlacementOrder::First, files, deletions, (placements, outsecs), incremental)
}

/// Ordinary placements in file and section order. The caller chooses
/// which output sections to collect and whether offsets affect their order.
#[inline]
pub fn placed_inputs(placements: &[&mut [Placement]]) -> impl Iterator<Item = (OutputSectionId, u64, InputSectionId)> {
    placements.iter().enumerate().flat_map(|(file, rows)| {
        rows.iter().enumerate().filter_map(move |(section, row)| {
            Some((row.out_sec.output_section()?, row.offset, InputSectionId::from_usize_unchecked(file, section)))
        })
    })
}

/// The inputs of an output section with their offsets, in ascending order.
#[inline(always)]
pub fn inputs_of(par: &Par, placements: &[&mut [Placement]], output: OutputSectionId) -> Vec<(u64, InputSectionId)> {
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

/// Script replay places planned outputs. Preserve the requested rank only
/// for inputs that still need ordinary placement.
pub fn ranked_orphans(
    wanted: &[InputSectionId],
    placements: &[&mut [Placement]],
    planned: impl Iterator<Item = OutputSectionId>,
) -> Vec<InputSectionId> {
    let planned: FxHashSet<_> = planned.collect();
    wanted
        .iter()
        .copied()
        .filter(|id| {
            placements[id.file().index()][id.section().index()]
                .out_sec
                .output_section()
                .is_some_and(|output| !planned.contains(&output))
        })
        .collect()
}

/// Move the sections in `wanted` behind the rest of their output sections,
/// in the order given (gold's `--section-ordering-file`).
pub fn place_last(
    par: &Par,
    wanted: &[InputSectionId],
    files: &[FileRef],
    deletions: &Deletions,
    placements: &mut [&mut [Placement]],
    outsecs: &mut [OutputSection],
    incremental: bool,
) -> Result<()> {
    place(par, wanted, PlacementOrder::Last, files, deletions, (placements, outsecs), incremental)
}

/// Order LLD constructor arrays while retaining numeric priority precedence.
pub fn place_arrays(
    par: &Par,
    wanted: &[InputSectionId],
    files: &[FileRef],
    deletions: &Deletions,
    placements: &mut [&mut [Placement]],
    outsecs: &mut [OutputSection],
    incremental: bool,
) -> Result<()> {
    place(par, wanted, PlacementOrder::Arrays, files, deletions, (placements, outsecs), incremental)
}

/// Inputs worth sharing between workers.
const PARALLEL: usize = 1 << 12;

fn place(
    par: &Par,
    wanted: &[InputSectionId],
    order: PlacementOrder,
    files: &[FileRef],
    deletions: &Deletions,
    (placements, outsecs): (&mut [&mut [Placement]], &mut [OutputSection]),
    incremental: bool,
) -> Result<()> {
    let first = !matches!(order, PlacementOrder::Last);
    let arrays = matches!(order, PlacementOrder::Arrays);
    const NONE: u32 = u32::MAX;
    // Each output the list names, and its place in `touched`.
    let mut slots = vec![NONE; outsecs.len()];
    let mut touched: Vec<(OutputSectionId, Vec<InputSectionId>)> = Vec::new();
    let mut named = FxHashSet::with_capacity_and_hasher(wanted.len(), Default::default());
    // An input listed twice takes its last place.
    for &section in wanted.iter().rev() {
        let p = &placements[section.file().index()][section.section().index()];
        let Some(output_section) = p.out_sec.output_section() else {
            continue;
        };
        let name = outsecs[output_section].name.as_ref();
        let array = matches!(name, b".init_array" | b".fini_array" | b".ctors" | b".dtors");
        if matches!(name, b".init" | b".fini") || array != arrays || !named.insert(section) {
            continue;
        }
        let slot = &mut slots[output_section.index()];
        if *slot == NONE {
            *slot = touched.len() as u32;
            touched.push((output_section, Vec::new()));
        }
        touched[*slot as usize].1.push(section);
    }
    if touched.is_empty() {
        return Ok(());
    }
    // Every other contribution to those sections: one pass over the
    // placements, taken only for a link that asked for this.
    let others: Vec<Vec<(u64, InputSectionId, u32)>> = par
        .iter(&*placements)
        .enumerate()
        .map(|(file, rows)| {
            let rows = rows.iter().enumerate().filter_map(|(section, row)| {
                let slot = slots[row.out_sec.output_section()?.index()];
                let input = InputSectionId::from_usize_unchecked(file, section);
                (slot != NONE && !named.contains(&input)).then_some((row.offset, input, slot))
            });
            rows.collect()
        })
        .collect();
    let mut others = bald_stable_buckets::group(par, &others, touched.len(), |&(.., slot)| slot as usize)
        .expect("fewer inputs than input section numbers, each with its output's slot");
    for (slot, (output, mut inputs)) in touched.into_iter().enumerate() {
        inputs.reverse();
        // What the list does not name stays exactly as it was.
        let range = others.range(slot);
        let rest = &mut others.items[range];
        if !rest.is_sorted() {
            par.sort_unstable(rest);
        }
        let rest = rest.iter().map(|&(_, input, _)| input);
        if first {
            inputs.extend(rest);
        } else {
            inputs.splice(0..0, rest);
        }
        let output = &mut outsecs[output];
        if arrays {
            inputs.sort_by_key(|section| {
                let file = files[section.file().index()];
                bald_layout_bin_names::init_priority(
                    file.section_name(&file.sections[section.section().index()]),
                    &output.name,
                    true,
                )
            });
        }
        let slot_name = incremental.then_some(&*output.name);
        // Reading the headers is the slow part; the offsets just add up.
        let geometry = |&section: &InputSectionId| input_geometry(files, deletions, section, slot_name);
        let mut geometry: Vec<(u64, u64)> = if inputs.len() < PARALLEL {
            inputs.iter().map(geometry).collect()
        } else {
            par.iter(&inputs).with_min_len(PARALLEL / 8).map(geometry).collect()
        };
        output.size = assign(&mut geometry, &output.name)?;
        store(&mut *placements, inputs.iter().zip(&geometry).map(|(&input, &(offset, _))| (input, offset)));
    }
    Ok(())
}

/// Give inputs offsets in this order from how far each advances the output
/// section and its alignment: [`offsets::assign`], naming the output section that is too large.
pub fn assign(geometry: &mut [(u64, u64)], output: &[u8]) -> Result<u64> {
    offsets::assign(geometry).map_err(|e| anyhow!("{}: {e}", String::from_utf8_lossy(output)))
}

/// An input of an output section with SHF_LINK_ORDER inputs, and what it describes.
#[derive(Clone, Copy)]
pub struct Linked {
    /// GNU ld puts inputs that describe nothing first, and LLD puts them last.
    pub last: bool,
    /// The place of the output section it describes among the others, or see `Place::key`.
    pub rank: u64,
    /// The offset in that output section, or see `Place::key`.
    pub offset: u64,
    pub input: InputSectionId,
    pub target: OutputSectionId,
}

/// Where a finished layout put an output section.
#[derive(Clone, Copy)]
pub struct Place {
    pub address: u64,
    /// Its place among all output sections by address.
    pub rank: u64,
}

impl Place {
    /// The rank and the offset for `Linked` of an input that describes `offset` in this section.
    /// GNU ld goes by the address of what is described, also where output sections share addresses
    /// (.tbss and sections that are not loaded). LLD goes by output section first.
    pub fn key(self, lld: bool, offset: u64) -> (u64, u64) {
        if lld { (self.rank, offset) } else { (self.address.wrapping_add(offset), self.rank) }
    }
}

/// Put inputs in the order of what they describe.
pub fn sort_linked(par: &bald_par::Par, rows: &mut [Linked]) {
    par.sort_unstable_by_key(rows, |row| (row.last, row.rank, (row.offset, row.input)));
}

/// The rows of a link's inputs.
pub trait Rows {
    /// Move an input within its output section.
    fn set_offset(&mut self, input: InputSectionId, offset: u64);
}

impl Rows for [&mut [Placement]] {
    #[inline(always)]
    fn set_offset(&mut self, input: InputSectionId, offset: u64) {
        self[input.file().index()][input.section().index()].offset = offset;
    }
}

/// Store the offset that each of these inputs got.
#[inline]
pub fn store<R: Rows + ?Sized>(rows: &mut R, offsets: impl Iterator<Item = (InputSectionId, u64)>) {
    for (input, offset) in offsets {
        rows.set_offset(input, offset);
    }
}

/// How far `section` advances its output, and its alignment. `slots` is the
/// output section's name in an --incremental link: its code sections then
/// advance by their slot, as the first layout gave them, so a later patch's
/// slot tail is still theirs alone.
fn input_geometry(
    files: &[FileRef],
    deletions: &Deletions,
    section: InputSectionId,
    slots: Option<&[u8]>,
) -> (u64, u64) {
    let file = &files[section.file().index()];
    let (size, align) = file.section_geometry(section.section().index());
    let size = size - deletions.total(section);
    let advance = slots.map_or(size, |name| {
        let header = &file.sections[section.section().index()];
        slot_advance(header.sh_type, header.sh_flags, name, size)
    });
    (advance, align)
}

/// Apply a sorted list of (old offset, input) pairs. Preserve the original
/// slot policy when recomputing both the input offsets and the output size.
pub fn lay_out_reordered(
    par: &bald_par::Par,
    files: &[FileRef],
    deletions: &Deletions,
    placements: &mut [&mut [Placement]],
    output: &mut OutputSection,
    inputs: &[(u64, InputSectionId)],
    incremental: bool,
) -> Result<()> {
    use rayon::iter::{IndexedParallelIterator, ParallelIterator};
    let slots = incremental.then_some(&*output.name);
    let mut geometry: Vec<(u64, u64)> = (par.iter(inputs).with_min_len(1024))
        .map(|&(_, section)| input_geometry(files, deletions, section, slots))
        .collect();
    output.size = assign(&mut geometry, &output.name)?;
    store(placements, inputs.iter().zip(&geometry).map(|(&(_, input), &(offset, _))| (input, offset)));
    Ok(())
}

/// Lay the inputs of `output` out back to back in this order. None of them
/// gets a slot in an --incremental link.
pub fn lay_out(
    files: &[FileRef],
    deletions: &Deletions,
    placements: &mut [&mut [Placement]],
    output: &mut OutputSection,
    inputs: &[InputSectionId],
) -> Result<()> {
    let mut geometry: Vec<_> = inputs.iter().map(|&section| input_geometry(files, deletions, section, None)).collect();
    output.size = assign(&mut geometry, &output.name)?;
    store(placements, inputs.iter().zip(&geometry).map(|(&input, &(offset, _))| (input, offset)));
    Ok(())
}

/// How far an --incremental layout advances past a section of `size` bytes
/// in the output section `out_name`: its slot when it gets one.
pub fn slot_advance(sh_type: u32, sh_flags: u64, out_name: &[u8], size: u64) -> u64 {
    if bald_layout_bin_names::incremental_pad_eligible(sh_type, sh_flags, out_name) {
        bald_layout_bin_names::incremental_slot(size)
    } else {
        size
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallGraphEdge {
    pub from: InputSectionId,
    pub to: InputSectionId,
    pub weight: u64,
}

const _: [(); std::mem::size_of::<(InputSectionId, InputSectionId, u64)>()] =
    [(); std::mem::size_of::<CallGraphEdge>()];

/// The call graph over input SECTIONS, aggregated from every source the link
/// was given.
///
/// The profile section holds one 8-byte call count per entry and names the
/// caller and callee through a pair of relocations against it — an encoding
/// that costs the compiler no symbol table of its own and costs the linker
/// nothing to read, since the relocation already says which symbol it means.
#[expect(clippy::too_many_arguments, reason = "the link's state and the Par its name search runs on")]
pub fn collect_call_graph(
    par: &Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    files: &[FileRef],
    resolution: &Resolution,
    profile_sort: bool,
    (text_edges, warn_missing): (&[NamedCallGraphEdge], Option<&[bald_dynamic::SharedObject]>),
    folded: &FxHashMap<InputSectionId, InputSectionId>,
    placements: &[&mut [Placement]],
) -> Result<Vec<CallGraphEdge>> {
    let output = |sec: InputSectionId| {
        placements
            .get(sec.file().index())
            .and_then(|f| f.get(sec.section().index()))
            .and_then(|p| p.out_sec.output_section())
    };
    // As lld's map: one edge per section pair, in the order first seen, the
    // weights summed. Self-calls and zero weights stay (each algorithm
    // treats them its own way); an edge between output sections cannot be
    // laid out and is dropped, as lld drops it.
    let mut index: FxHashMap<(InputSectionId, InputSectionId), usize> = FxHashMap::default();
    let mut out: Vec<CallGraphEdge> = Vec::new();
    let mut add = |from: InputSectionId, to: InputSectionId, weight: u64| {
        let from = folded.get(&from).copied().unwrap_or(from);
        let to = folded.get(&to).copied().unwrap_or(to);
        let Some(section) = output(from) else {
            return;
        };
        if output(to) != Some(section) {
            return;
        }
        let at = *index.entry((from, to)).or_insert_with(|| {
            out.push(CallGraphEdge { from, to, weight: 0 });
            out.len() - 1
        });
        out[at].weight = out[at].weight.saturating_add(weight);
    };

    // The text form first, as lld reads it: a build without instrumented
    // objects can write it by hand or generate it from a profile.
    let mut named_sections = FxHashMap::default();
    if !text_edges.is_empty() {
        let wanted: FxHashSet<&[u8]> =
            text_edges.iter().flat_map(|edge| [edge.caller.as_bytes(), edge.callee.as_bytes()]).collect();
        let found: Vec<(&[u8], InputSectionId)> = par
            .iter(files)
            .enumerate()
            .flat_map_iter(|(fi, obj)| {
                let wanted = &wanted;
                obj.symbols.iter().enumerate().filter_map(move |(si, symbol)| {
                    let section = obj.sym_real_section(si)?;
                    let name = wanted.get(obj.sym_name(symbol))?;
                    Some((*name, InputSectionId::from_usize_unchecked(fi, section.index())))
                })
            })
            .collect();
        // The last symbol of a name wins, as in lld.
        named_sections.extend(found);
    }
    // lld looks up a callee only once the caller has a section, and warns
    // about each name it cannot place.
    let mut referrers = Default::default();
    let mut lookup = |name: &[u8]| {
        let section = named_sections.get(name).copied();
        if let Some(dsos) = warn_missing
            && section.is_none_or(|input| output(folded.get(&input).copied().unwrap_or(input)).is_none())
        {
            bald_symbol_order_warnings::warn(
                diagnostics,
                (files, dsos, placements),
                &mut referrers,
                resolution,
                (name, section.is_some(), true),
                "call-graph ordering file",
            );
        }
        section
    };
    for edge in text_edges {
        if let Some(from) = lookup(edge.caller.as_bytes())
            && let Some(to) = lookup(edge.callee.as_bytes())
        {
            add(from, to, edge.weight);
        }
    }
    if profile_sort {
        for (fi, obj) in files.iter().enumerate() {
            if !obj.section_features.has_cg_profile() {
                continue;
            }
            for (idx, shdr) in obj.sections.iter().enumerate() {
                if shdr.sh_type != SHT_LLVM_CALL_GRAPH_PROFILE {
                    continue;
                }
                let counts = obj.section_bytes(idx)?;
                ensure!(counts.len().is_multiple_of(8), "{}: truncated call-graph profile weight", obj.name);
                let Some((rel_idx, rel)) = obj
                    .sections
                    .iter()
                    .enumerate()
                    .find(|(_, r)| matches!(r.sh_type, SHT_REL | SHT_RELA | SHT_CREL) && r.sh_info as usize == idx)
                else {
                    if !counts.is_empty() {
                        diagnostics.warn(format_args!("{}: call-graph profile has no relocation section", obj.name));
                    }
                    continue;
                };
                // ELF32 objects are normalized to ELF64 RELA by the input
                // reader. Native ELF64 profiles normally use REL, even when
                // the target's code relocations use RELA.
                let decoded = if rel.sh_type == SHT_CREL { Some(obj.relas_for(idx)?) } else { None };
                let raw = if decoded.is_none() { obj.section_bytes(rel_idx)? } else { &[] };
                let stride = if rel.sh_type == SHT_REL { 16 } else { 24 };
                let count_matches = match decoded {
                    Some(rows) => rows.len().is_multiple_of(2) && rows.len() / 2 == counts.len() / 8,
                    None => raw.len().is_multiple_of(2 * stride) && raw.len() / (2 * stride) == counts.len() / 8,
                };
                ensure!(count_matches, "{}: call-graph profile relocation count does not match weights", obj.name);
                for (index, count) in counts.as_chunks::<8>().0.iter().enumerate() {
                    let (from_sym, to_sym) = if let Some(rows) = decoded {
                        (rows.at(index * 2).sym() as usize, rows.at(index * 2 + 1).sym() as usize)
                    } else {
                        let pair = &raw[index * 2 * stride..(index + 1) * 2 * stride];
                        let caller = FixedRecord::<16>::at(pair, 0).context("call-graph caller relocation")?;
                        let callee = FixedRecord::<16>::at(pair, stride).context("call-graph callee relocation")?;
                        ((caller.u64_le::<8>() >> 32) as usize, (callee.u64_le::<8>() >> 32) as usize)
                    };
                    ensure!(
                        from_sym < obj.symbols.len() && to_sym < obj.symbols.len(),
                        "{}: call-graph profile symbol index out of range",
                        obj.name
                    );
                    let weight = u64::from_le_bytes(*count);
                    let (Some(from), Some(to)) =
                        (resolution.input_section(files, fi, from_sym), resolution.input_section(files, fi, to_sym))
                    else {
                        continue;
                    };
                    add(from, to, weight);
                }
            }
        }
    }
    // Deterministic order in, deterministic order out: the clustering reads
    // the edges in sequence, numbers the sections as it meets them, and
    // breaks ties by those numbers, as lld does.
    Ok(out)
}

/// `--print-symbol-order`: the symbols defined in each ordered section, in
/// the order the clustering produced — which is exactly the file
/// `--symbol-ordering-file` reads, so a build can measure once and reuse the
/// answer.
pub fn write_symbol_order(
    par: &bald_par::Par,
    report: &bald_call_graph_types::SymbolOrderReport<'_>,
    output_transaction: &bald_output_io::OutputTransaction,
    order: &[InputSectionId],
    files: &[FileRef],
    resolution: &Resolution,
) -> Result<()> {
    use std::io::Write as _;
    let Some(path) = report.take() else { return Ok(()) };
    let mut by_section: FxHashMap<InputSectionId, Vec<&[u8]>> = FxHashMap::default();
    let _ = resolution;
    let ordered: rustc_hash::FxHashSet<_> = order.iter().copied().collect();
    for (file_index, file) in files.iter().enumerate() {
        for (symbol_index, symbol) in file.symbols.iter().enumerate().skip(1) {
            if symbol.st_name != 0
                && let Some(section) = file.sym_real_section(symbol_index)
            {
                let key = InputSectionId::from_usize_unchecked(file_index, section.index());
                if ordered.contains(&key) {
                    by_section.entry(key).or_default().push(file.sym_name(symbol));
                }
            }
        }
    }
    let mut out = std::io::BufWriter::new(
        bald_output_io::create_artifact(par, path, output_transaction)
            .map_err(|e| anyhow::anyhow!("cannot write --print-symbol-order {}: {e}", path.display()))?,
    );
    for sec in order {
        let Some(names) = by_section.get(sec) else {
            continue;
        };
        for name in names {
            out.write_all(name)?;
            out.write_all(b"\n")?;
        }
    }
    out.flush()?;
    Ok(())
}

/// COMMON allocations follow LLD's input symbol insertion order, then explicit rank.
pub fn sort_commons(
    commons: &mut [(bald_input_types::GlobalId, u64, u64)],
    files: &[FileRef],
    resolution: &Resolution,
    wanted: &bald_symbol_list::SymbolList,
) {
    if commons.len() < 2 {
        return;
    }
    let mut order = FxHashMap::default();
    for file in files {
        for symbol in &file.symbols[file.first_global..] {
            if let Some(id) = resolution.lookup_idx(file.sym_name(symbol)) {
                let next = order.len();
                order.entry(id).or_insert(next);
            }
        }
    }
    let rank: FxHashMap<&[u8], usize> = wanted.iter().enumerate().rev().map(|(index, name)| (name, index)).collect();
    commons.sort_by_key(|&(id, _, _)| {
        (
            rank.get(resolution.globals[id.index()].name()).copied().unwrap_or(usize::MAX),
            order.get(&id).copied().unwrap_or(usize::MAX),
        )
    });
}
