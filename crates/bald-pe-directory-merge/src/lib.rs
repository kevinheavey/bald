//! Late PE section merges preserve the coordinates of each generated directory
//! and other reserved range while assigning input contributions to real headers.
use anyhow::{Context, Result, ensure};
use bald_arithmetic::checked_align_up;
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_UNINITIALIZED_DATA};
use bald_par::Par;
use bald_pe_placements::Placements;
use bald_pe_write_plan::OutSec;
use bald_pe_write_prepare::{MergedSection, Prepared};
use bald_pe_write_types::{CommonAlignment, OutputSectionId};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashMap;

fn align(value: u64, alignment: u64) -> Result<u64> {
    checked_align_up(value, alignment).context("PE directory merge alignment overflows")
}

/// Apply the directory-sensitive batch after every other synthetic reservation.
pub fn apply(par: &Par, prepared: &mut Prepared<'_>, section_layout: &[Vec<u8>]) -> Result<()> {
    apply_objects(par, prepared, section_layout, &[], CommonAlignment::Msvc)
}

/// Native chunks retain their individual alignment when joining an output.
pub fn apply_objects(
    par: &Par,
    prepared: &mut Prepared<'_>,
    section_layout: &[Vec<u8>],
    objects: &[CoffObject<'_>],
    common_alignment: CommonAlignment,
) -> Result<()> {
    if prepared.deferred_merges.len() <= 1 {
        apply_impl::<false>(par, prepared, section_layout, objects, common_alignment)
    } else {
        apply_impl::<true>(par, prepared, section_layout, objects, common_alignment)
    }
}

fn apply_impl<const BATCH: bool>(
    par: &Par,
    prepared: &mut Prepared<'_>,
    section_layout: &[Vec<u8>],
    objects: &[CoffObject<'_>],
    common_alignment: CommonAlignment,
) -> Result<()> {
    if prepared.deferred_merges.is_empty() {
        return Ok(());
    }
    let mut rules = std::mem::take(&mut prepared.deferred_merges);
    prepared.original_sizes = prepared.outsecs.iter().map(|section| section.size).collect();
    prepared.merged = vec![None; prepared.outsecs.len()];
    // Keep zero storage last, as for ordinary merges.
    rules.sort_by_key(|(from, _)| *from == b".bss");
    let mut holders = Holders::default();
    // The output sections each name of a rule has, in order.
    let mut named: FxHashMap<&[u8], Vec<OutputSectionId>> =
        rules.iter().flat_map(|&(from, to)| [(from, Vec::new()), (to, Vec::new())]).collect();
    for (i, section) in prepared.outsecs.iter().enumerate() {
        if let Some(ids) = named.get_mut(section.name.as_slice()) {
            ids.push(OutputSectionId::from_usize_unchecked(i));
        }
    }
    for (from, to) in rules {
        let first = prepared.out_index.get(from).or_else(|| named[from].first()).copied();
        let Some(first) = first else {
            continue;
        };
        let chars = prepared.outsecs[first.index()].chars & bald_coff_types::OUTPUT_CHARACTERISTICS_MASK;
        let sources: Vec<_> = (named[from].iter().copied())
            .filter(|id| {
                prepared.merged[id.index()].is_none()
                    && prepared.outsecs[id.index()].chars & bald_coff_types::OUTPUT_CHARACTERISTICS_MASK == chars
            })
            .collect();
        if sources.is_empty() {
            continue;
        }
        let destination = match (named[to].iter().copied()).find(|id| {
            prepared.merged[id.index()].is_none() && prepared.out_index.get(to).is_none_or(|known| known == id)
        }) {
            Some(id) => id,
            None => {
                let first = &prepared.outsecs[sources[0].index()];
                let chars = first.chars;
                let id = OutputSectionId::from_usize_unchecked(prepared.outsecs.len());
                prepared.outsecs.push(OutSec::unplaced(to, chars, 1, 0, false));
                prepared.out_index.insert(to, id);
                named.entry(to).or_default().push(id);
                prepared.original_sizes.push(0);
                prepared.merged.push(None);
                id
            }
        };
        for source in sources {
            ensure!(source != destination, "cyclic PE directory merge");
            if !prepared.gnu_ld
                && matches!(prepared.idata_section, Some(bald_pe_write_prepare::IdataSection::Short(out)) if out == source)
            {
                let base = align(prepared.outsecs[destination.index()].size, 4)?;
                prepared.idata_plan.align_tables(base);
                prepared.outsecs[source.index()].size = prepared.idata_plan.size;
                prepared.original_sizes[source.index()] = prepared.idata_plan.size;
            }
            let section = &prepared.outsecs[source.index()];
            let (source_align, source_size, source_raw, source_chars) =
                (section.align, section.size, section.has_raw, section.chars);
            let source_initialized = section.raw_size();
            if repack_native(par, prepared, objects, &mut holders, (source, destination), common_alignment)? {
                continue;
            }
            let target = &mut prepared.outsecs[destination.index()];
            let offset = align(target.size, source_align)?;
            target.initialized_size = Some(target.raw_size().max(if source_initialized == 0 {
                0
            } else {
                offset.checked_add(source_initialized).context("merged initialized size overflows")?
            }));
            target.size = offset.checked_add(source_size).context("merged PE directory size overflows")?;
            target.align = target.align.max(source_align);
            target.has_raw |= source_raw;
            target.take_contents_of(source_chars);
            if !BATCH {
                par.iter_mut(&mut prepared.placements).try_for_each(|placements| -> Result<()> {
                    for placement in
                        placements.each_mut().filter(|placement| !placement.dropped() && placement.out == source)
                    {
                        placement.out = destination;
                        placement.off =
                            placement.off.checked_add(offset).context("merged PE contribution overflows")?;
                    }
                    Ok(())
                })?;
                holders = Holders::default();
            }
            if from == b".tls" && offset != 0 {
                prepared.merged_tls.get_or_insert(source);
            }
            prepared.merged[source.index()] = Some(MergedSection { target: destination, offset });
        }
    }
    // Follow the planned moves once per contribution. Rescanning every input
    // placement for every source section makes multiple /MERGE rules cost
    // O(sources * contributions), even for contributions that never move.
    if BATCH && prepared.merged.iter().any(Option::is_some) {
        let merged = &prepared.merged;
        let sources: Vec<_> =
            merged.iter().enumerate().filter(|(_, merged)| merged.is_some()).map(|(id, _)| id).collect();
        let holders = holders.of(par, &prepared.placements);
        par.iter_mut(&mut prepared.placements).zip(holders).try_for_each(|(placements, holds)| -> Result<()> {
            if !sources.iter().any(|&source| *holds & Holders::bit(source) != 0) {
                return Ok(());
            }
            let mut overflows = false;
            placements.for_each_kept(|_, placement| {
                while let Some(merged) = merged[placement.out.index()] {
                    let (offset, overflow) = placement.off.overflowing_add(merged.offset);
                    overflows |= overflow;
                    placement.off = offset;
                    placement.out = merged.target;
                }
            });
            ensure!(!overflows, "merged PE contribution overflows");
            Ok(())
        })?;
    }
    prepared.order = bald_pe_write_prepare::synthetics::output_order_with_text(
        &prepared.outsecs,
        prepared.out_index.get(b".text".as_slice()).copied(),
    );
    prepared.order.retain(|section| prepared.merged[section.index()].is_none());
    bald_pe_write_prepare::synthetics::sort_by_section_layout(&mut prepared.order, &prepared.outsecs, section_layout);
    Ok(())
}

/// Which output sections each object may have contributions in: a bit for
/// each, shared by those 64 apart. Most sources of a merge, such as the import
/// tables or TLS, have few of a large link's millions of contributions.
#[derive(Default)]
struct Holders(Vec<u64>);

impl Holders {
    fn bit(output: usize) -> u64 {
        1 << (output % 64)
    }

    /// By object; read from the placements the first time.
    fn of(&mut self, par: &Par, placements: &[Placements]) -> &mut [u64] {
        if self.0.len() != placements.len() {
            self.0 = (par.iter(placements))
                .map(|places| places.kept().fold(0, |bits, (_, place)| bits | Self::bit(place.out.index())))
                .collect();
        }
        &mut self.0
    }
}

// The uniform-offset fast path is exact when the destination already meets
// the source alignment. Only a misaligned native-only source needs repacking.
// Traditional import plans also own reserved bytes between native chunks;
// retain their source-relative coordinates with the uniform-offset path.
fn repack_native(
    par: &Par,
    prepared: &mut Prepared<'_>,
    objects: &[CoffObject<'_>],
    holders: &mut Holders,
    (source, destination): (OutputSectionId, OutputSectionId),
    common_alignment: CommonAlignment,
) -> Result<bool> {
    let src = &prepared.outsecs[source.index()];
    if objects.is_empty()
        || src.chars & bald_coff_types::IMAGE_SCN_MEM_EXECUTE != 0
        || prepared.gnu_ld
        // The loader copies the TLS template as one aligned block.
        || src.name == b".tls"
        || prepared.outsecs[destination.index()].size.is_multiple_of(src.align)
        || prepared.traditional_import.is_some_and(|import| import.out == source)
    {
        return Ok(false);
    }
    let holders = holders.of(par, &prepared.placements);
    let holds = |holds: u64| holds & Holders::bit(source.index()) != 0;
    // The first contribution at offset 0, in input order, searched in
    // parallel.
    let first =
        par.iter(objects).zip(&prepared.placements).zip(&*holders).find_map_first(|((object, places), &bits)| {
            (places.kept().take_while(|_| holds(bits)))
                .find(|(_, place)| !place.folded && place.out == source && place.off == 0)
                .map(|(si, _)| object.sections[si].characteristics)
        });
    if first.is_some_and(|characteristics| bald_coff_types::align_of_characteristics(characteristics) >= src.align) {
        return Ok(false);
    }
    struct Chunk {
        old: u64,
        align: u64,
        size: u64,
        raw: bool,
        input: Option<(usize, usize)>,
    }
    // The source's contributions in input order, gathered in parallel
    // (serially, 70 ms of Chromium's millions of placements).
    let mut chunks: Vec<Chunk> = (par.iter(objects).zip(&prepared.placements).zip(&*holders).enumerate())
        .flat_map_iter(|(oi, ((object, places), &bits))| {
            (places.kept().take_while(move |_| holds(bits)))
                .filter(|(_, place)| !place.folded && place.out == source)
                .map(move |(si, place)| {
                    let header = &object.sections[si];
                    let raw = header.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0;
                    Chunk {
                        old: place.off,
                        align: bald_coff_types::align_of_characteristics(header.characteristics),
                        size: u64::from(header.contribution_size()),
                        raw,
                        input: Some((oi, si)),
                    }
                })
        })
        .collect();
    let symbols = &mut prepared.symbols;
    if symbols.common_out == Some(source) {
        let mut alignments = rustc_hash::FxHashMap::<u64, u64>::default();
        for object in objects {
            for value in object.directive_values(bald_coff_directive_option::DirectiveOption::AlignComm) {
                let Some(comma) = value.iter().rposition(|&b| b == b',') else {
                    continue;
                };
                let name =
                    value[..comma].strip_prefix(b"\"").and_then(|s| s.strip_suffix(b"\"")).unwrap_or(&value[..comma]);
                let Some(&old) = symbols.common_place.get(name) else {
                    continue;
                };
                if let Some(log) = std::str::from_utf8(&value[comma + 1..])
                    .ok()
                    .and_then(|s| s.parse::<u32>().ok())
                    .filter(|&n| n < 32)
                {
                    let alignment = alignments.entry(old).or_default();
                    *alignment = (*alignment).max(1u64 << log);
                }
            }
        }
        for &(old, size) in &symbols.common_spans {
            let alignment = common_alignment.for_size(size).max(alignments.get(&old).copied().unwrap_or(1));
            chunks.push(Chunk { old, align: alignment, size, raw: false, input: None });
        }
    }
    if chunks.is_empty() || chunks.iter().map(|c| c.old + c.size).max() != Some(src.size) {
        // Generated directories and reserved tails keep their original coordinates.
        return Ok(false);
    }
    // An empty section, such as the `.CRT$XCA` that marks the start of a list, comes before what
    // shares its offset, whatever the input order, and several there go by name, as when they got it.
    let name = |chunk: &Chunk| chunk.input.map(|(oi, si)| objects[oi].section_name_at(si));
    chunks.sort_by(|a, b| {
        (a.old, a.size != 0)
            .cmp(&(b.old, b.size != 0))
            .then_with(|| if a.size == 0 { name(a).cmp(&name(b)) } else { std::cmp::Ordering::Equal })
    });
    if chunks[0].align >= src.align {
        return Ok(false);
    }
    let source_chars = src.chars;
    let source_align = src.align;
    let mut cursor = prepared.outsecs[destination.index()].size;
    let mut raw_end = prepared.outsecs[destination.index()].raw_size();
    let mut offsets = rustc_hash::FxHashMap::default();
    for chunk in chunks {
        cursor = align(cursor, chunk.align)?;
        offsets.insert(chunk.old, cursor);
        if let Some((oi, si)) = chunk.input {
            let placement = &mut prepared.placements[oi][si];
            placement.out = destination;
            placement.off = cursor;
        }
        if chunk.raw {
            raw_end = raw_end.max(cursor + chunk.size);
        }
        cursor = cursor.checked_add(chunk.size).context("merged native chunk size overflows")?;
    }
    par.iter_mut(&mut prepared.placements).zip(holders).filter(|(_, bits)| holds(**bits)).for_each(|(places, bits)| {
        *bits |= Holders::bit(destination.index());
        places.for_each_kept(|_, place| {
            if place.out == source
                && let Some(&offset) = offsets.get(&place.off)
            {
                place.out = destination;
                place.off = offset;
            }
        });
    });
    if symbols.common_out == Some(source) {
        for offset in symbols.common_place.values_mut() {
            if let Some(&new) = offsets.get(offset) {
                *offset = new;
            }
        }
        for (offset, _) in &mut symbols.common_spans {
            if let Some(&new) = offsets.get(offset) {
                *offset = new;
            }
        }
        symbols.common_out = Some(destination);
    }
    let target = &mut prepared.outsecs[destination.index()];
    target.size = cursor;
    target.initialized_size = Some(raw_end);
    target.has_raw |= raw_end != 0;
    target.align = target.align.max(source_align);
    target.take_contents_of(source_chars);
    prepared.merged[source.index()] = Some(MergedSection { target: destination, offset: 0 });
    Ok(true)
}

/// Hidden source sections remain addressable by their original reserved ranges.
pub fn place_virtual(prepared: &mut Prepared<'_>) -> Result<()> {
    for (id, merged) in prepared.merged.iter().enumerate().filter_map(|(id, merged)| merged.map(|merged| (id, merged)))
    {
        let root = &prepared.outsecs[merged.target.index()];
        let (rva, file) = (root.rva, root.file_off);
        let raw = root.raw_size();
        place_alias(&mut prepared.outsecs[id], rva, file, raw, merged.offset).map_err(anyhow::Error::msg)?;
    }
    Ok(())
}

#[inline(always)]
fn place_alias(source: &mut OutSec, rva: u64, file: u64, raw: u64, offset: u64) -> Result<(), &'static str> {
    let initialized = raw.saturating_sub(offset);
    source.initialized_size = Some(initialized.min(source.size));
    source.has_raw = initialized != 0;
    source.rva = rva.checked_add(offset).ok_or("merged PE directory RVA overflows")?;
    source.file_off = file.checked_add(offset).ok_or("merged PE directory file offset overflows")?;
    Ok(())
}

/// The file ranges of the executable sections, which the image builder fills
/// with trap instructions, in order.
fn trap_filled(prepared: &Prepared<'_>) -> Result<Vec<(u64, u64)>> {
    let mut ranges = Vec::new();
    for section in &prepared.outsecs {
        if section.has_raw && section.chars & IMAGE_SCN_CNT_CODE != 0 {
            let raw = bald_pe_write_plan::aligned_size(section.raw_size(), prepared.file_align)?;
            ranges.push((section.file_off, section.file_off.saturating_add(raw)));
        }
    }
    ranges.sort_unstable();
    // Sections that share a file range must not hide a longer earlier one.
    ranges.dedup_by(|next, last| {
        let joined = next.0 <= last.1;
        if joined {
            last.1 = last.1.max(next.1);
        }
        joined
    });
    Ok(ranges)
}

/// Whether `size` bytes at `start` meet one of the ordered, disjoint `ranges`.
fn overlaps(ranges: &[(u64, u64)], start: u64, size: u64) -> bool {
    let next = ranges.partition_point(|&(_, end)| end <= start);
    ranges.get(next).is_some_and(|&(from, _)| size != 0 && from < start.saturating_add(size))
}

/// Trap-filled executable destinations must still contain zero-initialized storage.
pub fn zero_storage(par: &Par, file: &mut [u8], objects: &[CoffObject<'_>], prepared: &Prepared<'_>) -> Result<()> {
    if let Some(import) = prepared.traditional_import {
        let section = &prepared.outsecs[import.out.index()];
        let range = bald_pe_write_plan::output_range(
            file.len(),
            section.file_off + import.dir_off + import.dir_size - 20,
            20,
            "traditional null import descriptor",
        )?;
        file[range].fill(0);
    }
    // Most images need no visit to their input sections: zero-backed output
    // storage was already zeroed when the image buffer was allocated. Early
    // merges retain aliases in out_index; coalesced code/BSS retains both flags.
    if prepared.merged.is_empty()
        && !prepared.out_index.iter().any(|(name, id)| {
            let section = &prepared.outsecs[id.index()];
            section.has_raw
                && section.chars & IMAGE_SCN_CNT_CODE != 0
                && (*name != section.name.as_slice() || section.chars & IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0)
        })
    {
        return Ok(());
    }
    // The rest of the image is still as allocated. Zeroing it again would
    // bring in every page of zeros that the output file can leave as a hole.
    let trapped = trap_filled(prepared)?;
    // Scan the many input sections in parallel; few, if any, need a fill.
    let scanned: Vec<Result<Vec<_>>> = par
        .iter(objects)
        .zip(&prepared.placements)
        .map(|(object, placements)| {
            let mut ranges = Vec::new();
            for (si, placement) in object.zero_backed().map(|si| (si, &placements[si])) {
                let section = &object.sections[si];
                let target = &prepared.outsecs[placement.out.index()];
                if placement.dropped()
                    || placement.folded
                    || !object.section_data(section).is_empty()
                    || !target.has_raw
                {
                    continue;
                }
                let raw = bald_pe_write_plan::aligned_size(target.raw_size(), prepared.file_align)?;
                let size = u64::from(section.size_of_raw_data.max(section.virtual_size));
                let start = target.file_off + placement.off.min(raw);
                let size = size.min(raw.saturating_sub(placement.off));
                if overlaps(&trapped, start, size) {
                    ranges.push((start, size));
                }
            }
            Ok(ranges)
        })
        .collect();
    for object in scanned {
        for (offset, size) in object? {
            let range =
                bald_pe_write_plan::output_range(file.len(), offset, usize::try_from(size)?, "merged zero storage")?;
            file[range].fill(0);
        }
    }
    if let Some(out) = prepared.symbols.common_out {
        let section = &prepared.outsecs[out.index()];
        if prepared.outsecs[prepared.canonical(out).index()].has_raw {
            let root = &prepared.outsecs[prepared.canonical(out).index()];
            let raw = bald_pe_write_plan::aligned_size(root.raw_size(), prepared.file_align)?
                .saturating_sub(section.file_off.saturating_sub(root.file_off));
            // Those past the initialized data are not in the file.
            for &(offset, size) in prepared.symbols.common_spans.iter().filter(|&&(offset, _)| offset < raw) {
                if !overlaps(&trapped, section.file_off + offset, size.min(raw - offset)) {
                    continue;
                }
                let range = bald_pe_write_plan::output_range(
                    file.len(),
                    section.file_off + offset,
                    usize::try_from(size.min(raw - offset))?,
                    "merged common storage",
                )?;
                file[range].fill(0);
            }
        }
    }
    Ok(())
}
