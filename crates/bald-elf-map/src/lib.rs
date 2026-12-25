mod gnu;
mod lld;
pub mod output;
mod outputs;
use bald_input_types as input;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{Deletions, Placement};
use bald_resolve_types::{Definition, Resolution};
use outputs::Outputs;

#[derive(Clone, Copy)]
pub struct MapLayout<'a, 'link> {
    pub full: Option<&'a bald_layout_types::Layout<'link>>,
    pub order: &'a [OutputSectionId],
    pub outsecs: &'a [OutputSection],
    pub placements: &'a [&'link mut [Placement]],
    pub deletions: Option<&'a Deletions>,
    pub regions: &'a [bald_layout_script_types::MemoryRegionUsage],
    pub script: Option<&'a bald_script_sections::Sections>,
}

pub fn render_map(
    files: &[input::FileRef],
    resolution: &Resolution,
    layout: MapLayout<'_, '_>,
    (lld, demangle): (bool, bool),
) -> Vec<u8> {
    let mut out = Vec::new();
    render_map_into(&mut out, files, resolution, layout, (lld, demangle));
    out
}

/// Append the memory map after any archive member diagnostics.
pub fn render_map_into(
    out: &mut Vec<u8>,
    files: &[input::FileRef],
    resolution: &Resolution,
    layout: MapLayout<'_, '_>,
    (lld, demangle): (bool, bool),
) {
    render_map_in(None, out, files, resolution, layout, (lld, demangle));
}

/// Render into the destination, sharing large maps across the link's workers.
pub fn render_map_in(
    par: Option<&bald_par::Par>,
    out: &mut Vec<u8>,
    files: &[input::FileRef],
    resolution: &Resolution,
    layout: MapLayout<'_, '_>,
    (lld, demangle): (bool, bool),
) {
    let par = par.filter(|_| rayon::current_num_threads() > 1);
    if lld {
        lld::render((par, None), out, files, resolution, layout, demangle)
    } else {
        gnu::render((par, None), out, files, resolution, layout, demangle)
    }
}

/// Keep large parallel batches in their original buffers until the write.
pub fn render_map_parts(
    par: &bald_par::Par,
    prefix: &[u8],
    files: &[input::FileRef],
    resolution: &Resolution,
    layout: MapLayout<'_, '_>,
    (lld, demangle): (bool, bool),
) -> Vec<Vec<u8>> {
    let mut parts = Vec::new();
    let mut out = prefix.to_vec();
    let par = (rayon::current_num_threads() > 1).then_some(par);
    let target = (par, Some(&mut parts));
    if lld {
        lld::render(target, &mut out, files, resolution, layout, demangle)
    } else {
        gnu::render(target, &mut out, files, resolution, layout, demangle)
    }
    if !out.is_empty() {
        parts.push(out);
    }
    parts
}

type Destination<'a> = (Option<&'a bald_par::Par>, Option<&'a mut Vec<Vec<u8>>>);

/// Keep each input with its symbols. Bound the number of inputs in
/// flight and collect in input order regardless of worker scheduling.
fn append_rows<T: Sync>(
    (par, mut parts): Destination<'_>,
    out: &mut Vec<u8>,
    rows: &[T],
    render: impl Fn(&mut Vec<u8>, usize, &[T]) + Sync,
) {
    use rayon::iter::{IndexedParallelIterator, ParallelIterator};
    const CHUNK: usize = 1024;
    const BATCH: usize = 64 * CHUNK;
    let Some(par) = par.filter(|_| rows.len() >= 2 * CHUNK) else {
        render(out, 0, rows);
        return;
    };
    for (batch, part) in rows.chunks(BATCH).enumerate() {
        let chunks: Vec<_> = par
            .chunks(part, CHUNK)
            .enumerate()
            .map(|(i, rows)| {
                let mut chunk = Vec::with_capacity(rows.len() * 256);
                render(&mut chunk, batch * BATCH + i * CHUNK, rows);
                chunk
            })
            .collect();
        if let Some(parts) = parts.as_deref_mut() {
            if !out.is_empty() {
                parts.push(std::mem::take(out));
            }
            parts.extend(chunks);
        } else {
            for chunk in chunks {
                out.extend_from_slice(&chunk);
            }
        }
    }
}

/// What `collect` appends for each index below `count`, in index order. A
/// large link's sections and symbols are gathered by its workers, `grain`
/// indexes at a time.
fn gather<T: Send>(
    par: Option<&bald_par::Par>,
    (count, grain): (usize, usize),
    collect: impl Fn(usize, &mut Vec<T>) + Sync,
) -> Vec<T> {
    use rayon::iter::{IndexedParallelIterator, ParallelIterator};
    let run = |from: usize, to: usize| {
        let mut rows = Vec::new();
        (from..to).for_each(|index| collect(index, &mut rows));
        rows
    };
    let Some(par) = par.filter(|_| count > grain) else { return run(0, count) };
    let runs = (par.into_iter(0..count.div_ceil(grain)).with_max_len(1))
        .map(|at| run(at * grain, ((at + 1) * grain).min(count)))
        .collect();
    bald_parallel_write::par_flatten(par, runs)
}
/// Files and globals gathered at a time.
const FILES: usize = 8;
const GLOBALS: usize = 1 << 13;

/// The value `.symtab` gives a global, which GNU ld's map lists: an IFUNC's
/// is its resolver, where references (and `Global::value`) use its stub.
fn symtab_value(
    files: &[input::FileRef],
    layout: MapLayout<'_, '_>,
    (global, assigned): (&bald_resolve_types::Global<'_>, input::SymbolValue),
) -> u64 {
    if let Definition::Section(origin) = global.def
        && let Some(sym) = files[origin.file.index()].symbols.get(origin.sym.index())
        && sym.sym_type() == bald_elf_types::STT_GNU_IFUNC
        && let Some(section) = files[origin.file.index()].sym_real_section(origin.sym.index())
        && let Some(p) = layout.placements[origin.file.index()].get(section.index())
        && p.out_sec.output_section().is_some()
    {
        let id = input::InputSectionId::new(origin.file, section);
        let value = layout.deletions.map_or(sym.st_value, |d| d.remap(id, sym.st_value.into()).get());
        return layout.outsecs[p.out_sec.output_index()].addr + p.offset + value;
    }
    assigned.resolved_value()
}

/// Rebuilt input sections retain their ownership through their fragment maps.
fn contribution(
    files: &[input::FileRef],
    layout: MapLayout<'_, '_>,
    id: input::InputSectionId,
) -> Option<(OutputSectionId, u64, u64)> {
    let p = layout.placements[id.file().index()][id.section().index()];
    let size = files[id.file().index()].section_geometry(id.section().index()).0;
    if let Some(output) = p.out_sec.output_section() {
        if layout.full.is_some_and(|full| full.sections.icf_folded.contains(&id)) {
            return None;
        }
        return Some((output, p.offset, size - layout.deletions.map_or(0, |d| d.total(id))));
    }
    let full = layout.full?;
    if p.out_sec == bald_layout_placement::MERGE_SEC {
        let map = full.sections.merge.get(p.merge_map().index())?;
        let offset = map.map_offset(0).ok()?;
        return Some((map.outsec, offset, size));
    }
    if p.out_sec == bald_layout_placement::EH_FRAME_SEC {
        let mut start = u64::MAX;
        let mut end = 0;
        let frags = &full.synthetic.eh.frags;
        let first = frags.partition_point(|frag| frag.section < id);
        for frag in frags[first..].iter().take_while(|frag| frag.section == id) {
            start = start.min(frag.out_off);
            end = end.max(frag.out_off + full.synthetic.eh.output_len(frag));
        }
        if start != u64::MAX {
            return Some((full.synthetic.eh_sec?, full.synthetic.eh.base + start, end - start));
        }
    }
    None
}

/// The rows of one output section among those sorted by it.
fn of_output<T>(rows: &[T], section: OutputSectionId, output: impl Fn(&T) -> OutputSectionId) -> &[T] {
    let rows = &rows[rows.partition_point(|row| output(row) < section)..];
    &rows[..rows.partition_point(|row| output(row) == section)]
}

struct ExtraSymbol<'a> {
    output: OutputSectionId,
    value: u64,
    size: u64,
    align: u64,
    file: Option<usize>,
    name: &'a [u8],
}
/// Those of ordinary symbols that need a row of their own, by output section.
fn extra_symbols<'a, const LLD: bool>(
    par: Option<&bald_par::Par>,
    files: &[input::FileRef],
    resolution: &Resolution<'a>,
    layout: MapLayout<'_, '_>,
) -> Vec<ExtraSymbol<'a>> {
    let mut commons = rustc_hash::FxHashMap::default();
    let found = gather(par, (files.len(), FILES), |fi, found| {
        let file = files[fi];
        if file.symbol_features.commons() == Some(false) {
            return;
        }
        for (si, symbol) in file.symbols.iter().enumerate().skip(file.first_global) {
            if symbol.st_shndx == bald_elf_types::SHN_COMMON
                && let Some(&global) = resolution.file_globals[fi].get(si - file.first_global)
            {
                found.push((global, fi));
            }
        }
    });
    for (global, file) in found {
        commons.entry(global).or_insert(file);
    }
    let copies =
        layout.full.and_then(|full| full.dynamic.info.as_deref()).map(|info| &info.metadata.copies[..]).unwrap_or(&[]);
    let outputs = Outputs::new(layout);
    let copies: rustc_hash::FxHashSet<_> = copies.iter().map(|copy| copy.global.index()).collect();
    let extra = |index: usize| {
        let global = &resolution.globals[index];
        let assigned = resolution.values.get(input::GlobalId::from_usize_unchecked(index));
        let (size, align, file) = match global.def {
            Definition::Common { size, align, .. } => {
                (size, align, commons.get(&input::GlobalId::from_usize_unchecked(index)).copied())
            }
            Definition::Dynamic { size, .. } if copies.contains(&index) => (size, 1, None),
            Definition::Section(origin) if LLD && canonical_ifunc(files, layout, (global, assigned)) => {
                (files[origin.file.index()].symbols[origin.sym.index()].st_size, 1, None)
            }
            Definition::Section(_)
            | Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::Dynamic { .. }
            | Definition::DiscardedCommon { .. } => return None,
        };
        let value = assigned.resolved_value();
        Some(ExtraSymbol { output: outputs.at(value)?, value, size, align, file, name: global.name() })
    };
    let mut extras = gather(par, (resolution.globals.len(), GLOBALS), |index, rows| rows.extend(extra(index)));
    extras.sort_by_key(|extra| extra.output);
    extras
}

/// Map names follow the same driver-specific spelling as diagnostics.
fn symbol_name<'n, const LLD: bool>(name: &'n [u8], demangle: bool) -> std::borrow::Cow<'n, [u8]> {
    if demangle {
        let demangled = if LLD { bald_demangle::llvm(name) } else { bald_demangle::gnu(name) };
        if let Some(text) = demangled {
            return std::borrow::Cow::Owned(text.into_bytes());
        }
    }
    std::borrow::Cow::Borrowed(name)
}

fn canonical_ifunc(
    files: &[input::FileRef],
    layout: MapLayout<'_, '_>,
    (global, assigned): (&bald_resolve_types::Global<'_>, input::SymbolValue),
) -> bool {
    let Definition::Section(origin) = global.def else { return false };
    files[origin.file.index()].symbols[origin.sym.index()].sym_type() == bald_elf_types::STT_GNU_IFUNC
        && assigned.resolved_value() != symtab_value(files, layout, (global, assigned))
}

/// Veneers, by output section.
fn thunks(layout: MapLayout<'_, '_>) -> Vec<(OutputSectionId, u64, u64)> {
    let Some(full) = layout.full else { return Vec::new() };
    let shape = bald_output_synthetic::VeneerLayout::of(full);
    let outputs = Outputs::new(layout);
    let mut thunks: Vec<_> = (full.relocations.veneers)
        .iter()
        .filter_map(|veneer| {
            let section = veneer.section().or_else(|| outputs.at(veneer.address))?;
            Some((section, veneer.address, shape.veneer_len(veneer)))
        })
        .collect();
    thunks.sort_by_key(|&(section, ..)| section);
    thunks
}
