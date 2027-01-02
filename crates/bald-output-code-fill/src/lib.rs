use bald_address_domains::FileOffset;
use bald_par::Par;
use bald_parallel_write::SharedMut;
use bald_parallel_write::image::ImageMut;
use rayon::prelude::*;

use bald_elf_types::{Arch, SHF_EXECINSTR};
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Deletions;
use bald_layout_placement::{Placements, ehdr_size, phdr_size};
use bald_layout_types::ImageLayout;

#[derive(Clone, Copy)]
pub struct CodeFillLayout<'view, 'link> {
    pub arch: Arch,
    pub lld: bool,
    pub outsecs: &'view [OutputSection],
    /// Sections whose placements alias the copy retained by ICF.
    pub icf_folded: &'view bald_folded_sections::FoldedSections,
    pub placements: &'view [Placements],
    /// See `bald_layout_types::SectionLayout::placement_candidates`.
    pub placement_candidates: &'view [Option<&'link [u32]>],
    /// The fragment maps: a script's merged block in code is no gap.
    pub merge: &'view [bald_layout_merge_types::FragMap<'link>],
    pub deletions: &'view Deletions,
    pub image: &'view ImageLayout,
    /// Range-extension veneers and erratum stubs sit in exactly the kind of
    /// gap this fills. Keep those bytes for the synthetic writer.
    pub stubs: bald_output_synthetic::VeneerLayout<'view>,
    /// The linker's own contents ahead of input sections of their name
    /// (`.plt` with an input `.plt`): their writer's bytes, not padding.
    pub linker_contents: &'view [(OutputSectionId, u64, u64)],
    /// A script's data commands and fills: ld's no-op runs stop at each.
    pub script_writes: &'view [bald_layout_script_types::ScriptWrite],
}

impl CodeFillLayout<'_, '_> {
    /// May ordered copy jobs own the gaps in their executable sections?
    /// The caller also checks coverage of executable inputs. Keep the
    /// general walk where a gap could split, a fill pattern could change
    /// or a tail could need padding without a job to own it.
    pub fn can_pad_with_jobs(&self, spans: impl Iterator<Item = OutputSectionId>) -> bool {
        if self.image.incremental.uses_slots() || !self.deletions.is_empty() || stub_spans(self.stubs).next().is_some()
        {
            return false;
        }
        let code = |i: OutputSectionId| self.outsecs[i].flags & SHF_EXECINSTR != 0;
        if self.linker_contents.iter().any(|&(i, _, _)| code(i))
            || self.script_writes.iter().any(|write| code(write.out_sec))
        {
            return false;
        }
        simple_sections(self.outsecs, spans)
    }
}

fn simple_sections(outsecs: &[OutputSection], spans: impl Iterator<Item = OutputSectionId>) -> bool {
    let mut copied = vec![false; outsecs.len()];
    for span in spans {
        let Some(section) = outsecs.get(span.index()) else { return false };
        if section.is_nobits() {
            return false;
        }
        copied[span.index()] = true;
    }
    let mut ranges = Vec::new();
    for (i, section) in outsecs.iter().enumerate() {
        if section.is_nobits() || section.size == 0 {
            continue;
        }
        // Empty inputs can still leave an entire section to pad. A section
        // made solely by the linker has no such inputs and no copy job.
        // JobGap can represent up to u32::MAX bytes on either side.
        if section.flags & SHF_EXECINSTR != 0
            && (section.inputs.merged()
                || section.ignores_input_contents()
                || section.flags & bald_elf_types::SHF_COMPRESSED != 0
                || section.size > u64::from(u32::MAX)
                || section.inputs.any() && !copied[i])
        {
            return false;
        }
        let Some(end) = section.offset.checked_add(section.size) else { return false };
        ranges.push((section.offset, end));
    }
    // A script can nest one section in another. Let the usual gap walk
    // exclude those bytes from their host.
    ranges.sort_unstable();
    ranges.windows(2).all(|pair| pair[0].1 <= pair[1].0)
}

/// Fill the padding between an executable section's contributions with
/// no-ops, and under `--filler` the gaps between sections with its byte.
/// Reused outputs and some ordered writes fill code gaps while copying.
/// Relaxed x86 tails still need their correction after a reused copy.
pub fn write_code_fill(
    par: &Par,
    out: &mut ImageMut<'_>,
    files: &[FileRef],
    layout: CodeFillLayout<'_, '_>,
    copy_pads: bool,
) {
    write_gaps(par, prepare(out, &layout), files, layout, copy_pads, None);
}

fn prepare<'a>(out: &'a mut ImageMut<'_>, layout: &CodeFillLayout<'_, '_>) -> SharedMut<'a, u8> {
    if let Some(byte) = layout.image.filler {
        write_filler(out, layout, byte);
    }
    out.shared()
}

/// Ordered and reused runs already have a copy plan. A fresh placement
/// walk can also collect its per-file padding.
pub enum Padding<'view, 'link> {
    Separate,
    Ordered,
    Fresh(&'view FreshCopy<'view, 'link>),
}

impl<'view, 'link> Padding<'view, 'link> {
    pub fn planned(pad: bool) -> Self {
        if pad { Self::Ordered } else { Self::Separate }
    }

    pub fn fresh(self) -> &'view FreshCopy<'view, 'link> {
        let Self::Fresh(work) = self else { unreachable!("unplanned copy needs a placement walk") };
        work
    }
}

/// Build each file's executable extents as the fresh writer visits its
/// placements. A complete walk publishes a single set of gaps per file.
pub struct FreshCopy<'a, 'link> {
    layout: CodeFillLayout<'a, 'link>,
    files: &'a [FileRef<'link>],
    by_file: Option<&'a [bald_par::Once<FileFill>]>,
}

impl FreshCopy<'_, '_> {
    pub fn gathers(&self) -> bool {
        self.by_file.is_some()
    }

    #[inline]
    pub fn copy_file<E>(
        &self,
        fi: usize,
        mut copy: impl FnMut(usize, bald_layout_placement::Placement) -> Result<(), E>,
    ) -> Result<(), E> {
        let file = &self.layout.placements[fi];
        let listed = self.layout.placement_candidates.get(fi).copied().flatten();
        debug_assert!(bald_layout_placement::candidates_cover(file, listed));
        let candidates = bald_layout_placement::Candidates::new(listed, file.len());
        let Some(by_file) = &self.by_file else {
            for index in candidates {
                copy(index, file.at(index))?;
            }
            return Ok(());
        };
        let mut fill = FileFill::default();
        for index in candidates {
            let p = file.at(index);
            let Some(section) = p.out_sec.output_section() else { continue };
            let id = InputSectionId::from_usize_unchecked(fi, index);
            if self.layout.icf_folded.contains(&id) {
                continue;
            }
            if let Some(out) = self.layout.outsecs.get(section.index())
                && out.flags & SHF_EXECINSTR != 0
                && !out.is_nobits()
                && out.size > 0
            {
                let size = self.files[fi].section_geometry(index).0;
                if size != 0 {
                    fill.add(section, p.offset, size, false);
                }
            }
            copy(index, p)?;
        }
        assert!(by_file[fi].set(fill).is_ok());
        Ok(())
    }
}

/// The fresh writer visits each file once with [`FreshCopy::copy_file`].
/// With folded aliases the copy and padding need the same membership
/// tests. Fuse the walks unless recording cached jobs, relaxing sections,
/// using incremental slots or copying a preordered plan. A failed walk
/// never publishes incomplete extents. The shared view cannot escape.
///
/// ```compile_fail
/// use bald_output_code_fill::{CodeFillLayout, copy_with_code_fill};
/// use bald_parallel_write::{SharedMut, image::ImageMut};
///
/// fn escape<'a>(
///     par: &bald_par::Par,
///     out: &'a mut ImageMut<'_>,
///     layout: CodeFillLayout<'_, '_>,
/// ) -> SharedMut<'a, u8> {
///     copy_with_code_fill(par, out, &[], layout, true, |_, view, _| Ok::<_, ()>(view)).unwrap()
/// }
/// ```
pub fn copy_with_code_fill<'a, 'link, R: Send, E: Send>(
    par: &Par,
    out: &mut ImageMut<'_>,
    files: &'a [FileRef<'link>],
    layout: CodeFillLayout<'a, 'link>,
    unplanned: bool,
    copy: impl FnOnce(&Par, SharedMut<'_, u8>, Padding<'_, 'link>) -> Result<R, E> + Send,
) -> Result<R, E> {
    let output = prepare(out, &layout);
    let work = FreshCopy { layout, files, by_file: None };
    if unplanned
        && layout.deletions.is_empty()
        && !layout.image.incremental.uses_slots()
        && !layout.icf_folded.is_empty()
    {
        let slots: Vec<_> = (0..files.len()).map(|_| bald_par::Once::new()).collect();
        let work = FreshCopy { by_file: Some(&slots), ..work };
        let result = copy(par, output, Padding::Fresh(&work))?;
        let per_file = slots.into_iter().map(|f| f.into_inner().expect("missing fresh copy")).collect();
        write_gaps(par, output, files, layout, false, Some(per_file));
        Ok(result)
    } else {
        par.join(
            |par| write_gaps(par, output, files, layout, false, None),
            |par| copy(par, output, Padding::Fresh(&work)),
        )
        .1
    }
}

fn write_gaps(
    par: &Par,
    output: SharedMut<'_, u8>,
    files: &[FileRef],
    layout: CodeFillLayout<'_, '_>,
    copy_pads: bool,
    gathered: Option<Vec<FileFill>>,
) {
    let relaxed_x86 = layout.lld && layout.arch.is_x86_family() && !layout.deletions.is_empty();
    if copy_pads && !relaxed_x86 {
        return;
    }
    let exec: Vec<bool> =
        layout.outsecs.iter().map(|o| o.flags & SHF_EXECINSTR != 0 && !o.is_nobits() && o.size > 0).collect();
    if !exec.iter().any(|&e| e) {
        return;
    }
    let size_of = |fi: usize, shndx: usize| {
        files[fi].section_geometry(shndx).0 - layout.deletions.total(InputSectionId::from_usize_unchecked(fi, shndx))
    };
    // Reading each contribution's size touches its section header again,
    // which is the expensive half. Files are walked in parallel and find the
    // gaps between their own contributions; only the cursor over each file's
    // per-section extent is serial.
    // A folded section points back to its representative. Counting both
    // makes ordered code appear out of order, sending the entire output
    // section through a second scan and sort. ICF requires equal sizes.
    // Keep both ranges when relaxation may have changed their lengths.
    let skip_aliases = layout.deletions.is_empty() && !layout.icf_folded.is_empty();
    let contributions = |fi: usize, file: &Placements, each: &mut dyn FnMut(OutputSectionId, u64, u64)| {
        let listed = layout.placement_candidates.get(fi).copied().flatten();
        debug_assert!(bald_layout_placement::candidates_cover(file, listed));
        for shndx in bald_layout_placement::Candidates::new(listed, file.len()) {
            let p = &file.at(shndx);
            let Some(section) = p.out_sec.output_section() else {
                continue;
            };
            if !exec[section.index()] {
                continue;
            }
            if skip_aliases && layout.icf_folded.contains(&InputSectionId::from_usize_unchecked(fi, shndx)) {
                continue;
            }
            let size = size_of(fi, shndx);
            if size > 0 {
                each(section, p.offset, size);
            }
        }
    };
    // Only `--incremental` slots read every contribution afterwards; the
    // rare out-of-order section walks its files again. Keeping all of them
    // cost ~360 MiB of fresh pages on a Chrome debug link.
    let keep_found = layout.image.incremental.uses_slots() && layout.arch.is_x86_family();
    let per_file: Vec<FileFill> = gathered.unwrap_or_else(|| {
        par.iter(layout.placements)
            .enumerate()
            .map(|(fi, file)| {
                let mut fill = FileFill::default();
                contributions(fi, file, &mut |section, offset, size| fill.add(section, offset, size, keep_found));
                fill
            })
            .collect()
    });
    let mut cursor = vec![0u64; layout.outsecs.len()];
    // A section whose contributions did NOT come out in ascending order
    // — `--symbol-ordering-file`, `--reverse-sections`, the constructor
    // sort — cannot be read with a cursor, and reading it wrong would
    // fill over real code. Those few are collected and sorted below.
    let mut jumbled = vec![false; layout.outsecs.len()];
    let mut fills: Vec<(OutputSectionId, u64, u64)> = Vec::new();
    for file in &per_file {
        for &(sec, first, end, local_jumbled) in &file.extents {
            let at = &mut cursor[sec.index()];
            if first < *at || local_jumbled {
                jumbled[sec.index()] = true;
            } else if first > *at {
                fills.push((sec, *at, first - *at));
            }
            *at = (*at).max(end);
        }
    }
    // The tail — the slack `--incremental` leaves after the last
    // contribution is padding too. Only for sections that received inputs,
    // if only empty ones: the linker's own executable sections (`.plt`,
    // `.iplt`) have none, and their bytes are written by the code that
    // knows what they are.
    for (i, at) in cursor.iter().enumerate() {
        let inputs = *at > 0 || layout.outsecs[i].inputs.any();
        if exec[i] && inputs && layout.outsecs[i].size > *at && !jumbled[i] {
            fills.push((OutputSectionId::from_usize_unchecked(i), *at, layout.outsecs[i].size - *at));
        }
    }
    let mut jumbled_fills = Vec::new();
    if jumbled.iter().any(|&j| j) {
        fills.retain(|&(sec, _, _)| !jumbled[sec.index()]);
        // Keyed by file position: sections occupy disjoint file ranges, so
        // each section's pieces stay together, in offset order.
        let jumbled_pieces = |fi: usize, file: &Placements| {
            let mut pieces = Vec::new();
            contributions(fi, file, &mut |sec, off, size| {
                if jumbled[sec.index()] {
                    pieces.push((layout.outsecs[sec].offset + off, size, sec));
                }
            });
            pieces
        };
        let mut pieces: Vec<(FileOffset, u64, OutputSectionId)> = if rayon::current_num_threads() == 1 {
            (layout.placements.iter().enumerate()).flat_map(|(fi, file)| jumbled_pieces(fi, file)).collect()
        } else {
            let pieces = par.iter(layout.placements).enumerate().map(|(fi, file)| jumbled_pieces(fi, file)).collect();
            bald_parallel_write::par_flatten(par, pieces)
        };
        bald_bucket_sort::sort_by_position(par, &mut pieces, |&(at, _, _)| at.get());
        jumbled_fills = jumbled_gaps(par, &pieces, layout.outsecs);
    }
    let mut veneer_spans: Vec<(usize, usize)> = stub_spans(layout.stubs).collect();
    // A linker-made section a script pattern put inside an executable one
    // (`.plt` in `.text`) is no gap either: its own writer fills it, perhaps
    // beside this one. `(COPY)` hosts are not even allocated.
    let mut by_offset: Vec<&OutputSection> = layout.outsecs.iter().filter(|s| !s.is_nobits() && s.size > 0).collect();
    by_offset.sort_unstable_by_key(|s| (s.offset, std::cmp::Reverse(s.size)));
    let mut host: Option<&OutputSection> = None;
    for s in by_offset {
        match host {
            Some(h) if s.offset + s.size <= h.offset + h.size => {
                if h.flags & SHF_EXECINSTR != 0 {
                    veneer_spans.push((s.offset.get() as usize, (s.offset + s.size).get() as usize));
                }
            }
            _ => host = Some(s),
        }
    }
    for &(section, start, end) in layout.linker_contents {
        let at = layout.outsecs[section].offset.get() as usize;
        veneer_spans.push((at + start as usize, at + end as usize));
    }
    // GNU restarts no-ops after script data. LLD fills the original input
    // gap first, then script data overwrites its bytes without resetting the
    // pattern's phase. The auxiliary script writer runs after content joins.
    // `.init` and `.fini` get no-ops there too, which must end at the data.
    for write in layout.script_writes {
        if bald_elf_code_fill::traps(layout.lld, &layout.outsecs[write.out_sec].name) {
            continue;
        }
        // An empty write ends a padding statement: the no-ops restart there.
        if exec.get(write.out_sec.index()).is_some_and(|&e| e) && (!write.pattern.is_empty() || write.len == 0) {
            let at = (layout.outsecs[write.out_sec].offset + write.offset).get() as usize;
            veneer_spans.push((at, at + write.len as usize));
        }
    }
    for map in layout.merge {
        let section = &layout.outsecs[map.outsec];
        if section.inputs.merged() && section.flags & SHF_EXECINSTR != 0 {
            let frags = map.fragments();
            let start = frags.iter().map(|f| f.out_off).min().unwrap_or(0);
            let end = frags.iter().map(|f| f.out_off + f.len).max().unwrap_or(0);
            let at = section.offset.get() as usize;
            veneer_spans.push((at + start as usize, at + end as usize));
        }
    }
    // `--incremental` slots: a patch refills a function's slot from its new
    // end to the slot's end, so the no-ops of a full link restart there
    // too, rather than running on into the alignment padding that follows.
    // Only x86's no-ops vary in length; elsewhere the split changes nothing.
    if layout.image.incremental.uses_slots() && layout.arch.is_x86_family() {
        let slotted =
            |section: OutputSectionId| exec[section.index()] && layout.outsecs[section].name.starts_with(b".text");
        let ends = (per_file.iter().flat_map(|file| &file.found))
            .filter(|&&(section, _, size)| size > 0 && slotted(section))
            .map(|&(section, offset, size)| {
                let at = layout.outsecs[section].offset + offset;
                let end = (at + bald_incremental_slots::incremental_slot_of(size)).get() as usize;
                (end, end)
            });
        veneer_spans.extend(ends);
    }
    veneer_spans.sort_unstable();
    // A split point inside a span is no split: the spans must not nest.
    let mut reach = 0;
    veneer_spans.retain(|&(start, end)| {
        let keep = start != end || start >= reach;
        reach = reach.max(end);
        keep
    });
    // Only relaxed x86 tails can fall through into an alignment gap.
    let mut fallthrough = Vec::new();
    if relaxed_x86 {
        for (fi, rows) in layout.placements.iter().enumerate() {
            for (si, p) in rows.iter().enumerate() {
                let id = InputSectionId::from_usize_unchecked(fi, si);
                let Some(sec) = p.out_sec.output_section() else {
                    continue;
                };
                if !exec[sec.index()] {
                    continue;
                }
                let original = files[fi].section_geometry(si).0;
                if layout
                    .deletions
                    .ranges(id)
                    .last()
                    .is_some_and(|&(at, len)| u64::from(at) + u64::from(len) == original)
                {
                    fallthrough.push((sec, p.offset + size_of(fi, si)));
                }
            }
        }
    }
    fallthrough.sort_unstable();
    let out_len = output.len();
    let arch = layout.arch;
    let outsecs = &layout.outsecs;
    let veneer_spans = &veneer_spans;
    let fill_gap = |&(sec, offset, len): &(OutputSectionId, u64, u64)| {
        let osec = &outsecs[sec];
        let start = (osec.offset + offset).get() as usize;
        let end = (start + len as usize).min(out_len);
        let mut at = start;
        // SAFETY: `start..end` is a gap between two contributions of one
        // output section, so no copy job and no other worker writes it.
        let fill = |from: usize, to: usize| {
            if to > from {
                let slice = unsafe { output.range(from..to) };
                bald_elf_code_fill::code_fill_for(
                    arch,
                    bald_elf_code_fill::traps(layout.lld, &osec.name)
                        && fallthrough.binary_search(&(sec, offset)).is_err(),
                    slice,
                    from as u64,
                );
            }
        };
        // Veneer spans are sorted and disjoint, so their ends ascend too.
        let first = veneer_spans.partition_point(|&(_, ve)| ve <= at);
        for &(vs, ve) in &veneer_spans[first..] {
            if vs >= end {
                break;
            }
            fill(at, vs);
            at = at.max(ve);
        }
        fill(at, end);
    };
    par.join(
        |par| par.iter(&fills).chain(par.iter(&jumbled_fills).flatten()).for_each(fill_gap),
        |par| {
            // The common case has many small files. Keep each file's gaps
            // together and avoid a serial pass building a second index.
            par.iter(&per_file)
                .map(|file| file.gaps.as_slice())
                .flatten()
                .filter(|gap| !jumbled[gap.0.index()])
                .for_each(fill_gap);
        },
    );
}

/// The gaps of jumbled sections, from their pieces sorted by file position:
/// before each section's first piece, between pieces, and after the last.
/// Chrome orders a million functions, so chunks of the pieces find their
/// gaps in parallel, each starting from where the pieces before it end.
fn jumbled_gaps(
    par: &Par,
    pieces: &[(FileOffset, u64, OutputSectionId)],
    outsecs: &[OutputSection],
) -> Vec<Vec<(OutputSectionId, u64, u64)>> {
    if rayon::current_num_threads() == 1 {
        return vec![serial_gaps(pieces, outsecs)];
    }
    let chunk = pieces.len().div_ceil(rayon::current_num_threads() * 4).max(1 << 12);
    let chunks: Vec<_> = pieces.chunks(chunk).collect();
    // Each chunk's last section and how far that section's pieces in the
    // chunk reach, as an offset in the section. Sections occupy disjoint
    // file ranges, so a chunk whose last section continues the one before
    // it holds no other.
    let reach = |s: OutputSectionId, at: FileOffset, size: u64| at - outsecs[s].offset + size;
    let summaries: Vec<(OutputSectionId, u64)> = par
        .iter(&chunks)
        .map(|chunk| {
            let last = chunk[chunk.len() - 1].2;
            let end = chunk
                .iter()
                .rev()
                .take_while(|&&(_, _, s)| s == last)
                .map(|&(at, size, s)| reach(s, at, size))
                .max()
                .unwrap_or(0);
            (last, end)
        })
        .collect();
    let mut starts: Vec<Option<(OutputSectionId, u64)>> = Vec::with_capacity(chunks.len() + 1);
    let mut current = None;
    for &(last, end) in &summaries {
        starts.push(current);
        current = Some(match current {
            Some((section, at)) if section == last => (section, end.max(at)),
            _ => (last, end),
        });
    }
    let tail = |(section, at): (OutputSectionId, u64)| {
        let size = outsecs[section].size;
        (size > at).then_some((section, at, size - at))
    };
    let mut gaps: Vec<Vec<_>> = par
        .iter(&chunks)
        .zip(starts)
        .map(|(chunk, mut current)| {
            let mut gaps = Vec::new();
            for &(at, size, s) in chunk.iter() {
                let off = at - outsecs[s].offset;
                if current.is_none_or(|(section, _)| section != s) {
                    gaps.extend(current.and_then(tail));
                    current = Some((s, 0));
                }
                let Some((_, reached)) = current.as_mut() else {
                    unreachable!("a section was just started");
                };
                if off > *reached {
                    gaps.push((s, *reached, off - *reached));
                }
                *reached = (*reached).max(off + size);
            }
            gaps
        })
        .collect();
    gaps.push(current.and_then(tail).into_iter().collect());
    gaps
}

/// A single worker needs neither chunk summaries nor a second scan of pieces.
fn serial_gaps(
    pieces: &[(FileOffset, u64, OutputSectionId)],
    outsecs: &[OutputSection],
) -> Vec<(OutputSectionId, u64, u64)> {
    let Some(&(_, _, first)) = pieces.first() else {
        return Vec::new();
    };
    let mut gaps = Vec::with_capacity(pieces.len() / 2);
    let mut section = first;
    let mut base = outsecs[section].offset;
    let mut reached = 0;
    for &(at, size, next) in pieces {
        if section != next {
            if outsecs[section].size > reached {
                gaps.push((section, reached, outsecs[section].size - reached));
            }
            section = next;
            base = outsecs[section].offset;
            reached = 0;
        }
        let offset = at - base;
        if offset > reached {
            gaps.push((section, reached, offset - reached));
        }
        reached = reached.max(offset + size);
    }
    if outsecs[section].size > reached {
        gaps.push((section, reached, outsecs[section].size - reached));
    }
    gaps
}

/// `--filler`: every byte of the file that neither the headers nor a section
/// occupies — the gaps between sections and the padding that aligns them in
/// the file, which are otherwise zero. Padding inside a section is not a gap
/// here; it is filled as it always is, as Mold does too.
fn write_filler(out: &mut ImageMut<'_>, layout: &CodeFillLayout<'_, '_>, byte: u8) {
    let arch = layout.arch;
    let headers_end = ehdr_size(arch) + layout.image.phnum * phdr_size(arch);
    let mut taken: Vec<(u64, u64)> = layout
        .outsecs
        .iter()
        .filter(|s| !s.is_nobits() && s.size > 0)
        .map(|s| (s.offset.get(), (s.offset + s.size).get()))
        .collect();
    taken.sort_unstable();
    let len = out.len() as u64;
    let mut at = headers_end.min(len);
    for (start, end) in taken {
        let start = start.min(len);
        if start > at {
            out[at as usize..start as usize].fill(byte);
        }
        at = at.max(end.min(len));
    }
    out[at as usize..len as usize].fill(byte);
}

/// One file's executable contributions, the gaps between them, and per
/// output section its first offset, end, and whether it went backwards.
#[derive(Default)]
struct FileFill {
    found: Vec<(OutputSectionId, u64, u64)>,
    gaps: Vec<(OutputSectionId, u64, u64)>,
    extents: Vec<(OutputSectionId, u64, u64, bool)>,
    index: Option<Box<rustc_hash::FxHashMap<OutputSectionId, usize>>>,
}

impl FileFill {
    fn add(&mut self, section: OutputSectionId, offset: u64, size: u64, keep: bool) {
        if keep {
            self.found.push((section, offset, size));
        }
        // Ordinary files contribute to few outputs. Index only the large
        // --unique case, preserving the allocation-free small-file walk.
        let position = match &self.index {
            Some(index) => index.get(&section).copied(),
            None => self.extents.iter().position(|extent| extent.0 == section),
        };
        match position.map(|index| &mut self.extents[index]) {
            Some((_, _, at, jumbled)) => {
                if offset < *at {
                    *jumbled = true;
                } else if offset > *at {
                    self.gaps.push((section, *at, offset - *at));
                }
                *at = (*at).max(offset + size);
            }
            None => {
                let position = self.extents.len();
                self.extents.push((section, offset, offset + size, false));
                if let Some(index) = &mut self.index {
                    index.insert(section, position);
                } else if self.extents.len() == 8 {
                    self.index =
                        Some(Box::new(self.extents.iter().enumerate().map(|(i, extent)| (extent.0, i)).collect()));
                }
            }
        }
    }
}

/// The file ranges of range-extension veneers and erratum patch stubs:
/// their writer's bytes inside executable sections, not padding.
pub fn stub_spans(stubs: bald_output_synthetic::VeneerLayout<'_>) -> impl Iterator<Item = (usize, usize)> + '_ {
    let veneers = stubs.veneers.iter().filter_map(move |veneer| {
        let at = bald_output_synthetic::veneer_offset(stubs.outsecs, veneer)?;
        Some((at, at + stubs.veneer_len(veneer) as usize))
    });
    let patches = stubs.patches.iter().filter_map(move |patch| {
        let at = bald_output_synthetic::offset_in(stubs.outsecs, patch.section, patch.stub)?;
        Some((at, at + stubs.patch_len(patch) as usize))
    });
    veneers.chain(patches)
}

#[cfg(test)]
mod tests {
    use super::jumbled_gaps;
    use bald_address_domains::FileOffset;
    use bald_address_domains::Lma;
    use bald_layout_merge_types::{OutputSection, OutputSectionId};

    /// The single-threaded scan `jumbled_gaps` replaced.
    fn serial(
        pieces: &[(FileOffset, u64, OutputSectionId)],
        outsecs: &[OutputSection],
    ) -> Vec<(OutputSectionId, u64, u64)> {
        let mut fills = Vec::new();
        let mut current: Option<(OutputSectionId, u64)> = None;
        for &(at, size, s) in pieces {
            let off = at - outsecs[s].offset;
            if current.is_none_or(|(section, _)| section != s) {
                if let Some((section, at)) = current
                    && outsecs[section].size > at
                {
                    fills.push((section, at, outsecs[section].size - at));
                }
                current = Some((s, 0));
            }
            let (_, at) = current.get_or_insert((s, 0));
            if off > *at {
                fills.push((s, *at, off - *at));
            }
            *at = (*at).max(off + size);
        }
        if let Some((section, at)) = current
            && outsecs[section].size > at
        {
            fills.push((section, at, outsecs[section].size - at));
        }
        fills
    }

    fn sections(sizes: &[u64]) -> Vec<OutputSection> {
        let mut outsecs = Vec::new();
        let mut offset = 0x1000;
        for &size in sizes {
            outsecs.push(OutputSection {
                mbind_node: 0,
                name: Box::default(),
                flags: 0,
                sh_type: 0,
                align: 1,
                size,
                entsize: 0,
                addr: 0,
                lma: Lma::new(0),
                offset: FileOffset::new(offset),
                rank: 0,
                inputs: bald_output_section_bits::HostedInputs::NONE,
                script_command: None,
                script_name_primary: true,
                backend_metadata: bald_output_section_bits::BackendMetadata::NONE,
                script_input_policy: bald_output_section_bits::ScriptInputPolicy::NONE,
            });
            offset += size + 512;
        }
        outsecs
    }

    #[test]
    fn only_ordinary_code_with_a_copy_job_can_own_its_padding() {
        let text = OutputSectionId::from_usize_unchecked(0);
        let mut outsecs = sections(&[37, 29, 17]);
        outsecs[0].flags = bald_elf_types::SHF_EXECINSTR;
        outsecs[0].inputs.add_ordinary();
        // A synthetic PLT with no inputs needs no copy or padding.
        outsecs[2].flags = bald_elf_types::SHF_EXECINSTR;
        let eligible = |sections: &[OutputSection]| super::simple_sections(sections, [text].into_iter());
        assert!(eligible(&outsecs));
        assert!(!super::simple_sections(&outsecs, std::iter::empty()));
        let rejects = |change: fn(&mut [OutputSection])| {
            let mut sections = outsecs.clone();
            change(&mut sections);
            assert!(!eligible(&sections));
        };
        rejects(|s| s[0].inputs.add_merged());
        rejects(|s| s[0].inputs.set_cleared(true));
        rejects(|s| s[0].flags |= bald_elf_types::SHF_COMPRESSED);
        rejects(|s| s[1].offset = s[0].offset + 3);
        rejects(|s| s[2].inputs.add_ordinary());
        outsecs[0].size = u64::from(u32::MAX);
        assert!(eligible(&outsecs[..1]));
        outsecs[0].size += 1;
        assert!(!eligible(&outsecs[..1]));
    }

    #[test]
    fn single_and_multiple_workers_fill_exactly_the_unoccupied_bytes() {
        let outsecs = sections(&[41, 128, 3]);
        let mut pieces = Vec::new();
        for (index, ranges) in [vec![(3, 7), (7, 10), (30, 5)], vec![(1, 4), (12, 9), (90, 5), (93, 12)], vec![(1, 1)]]
            .into_iter()
            .enumerate()
        {
            let section = OutputSectionId::from_usize_unchecked(index);
            pieces.extend(ranges.into_iter().map(|(offset, size)| (outsecs[section].offset + offset, size, section)));
        }
        pieces.sort_unstable();
        let mut occupied: Vec<Vec<bool>> = outsecs.iter().map(|section| vec![false; section.size as usize]).collect();
        for &(at, size, section) in &pieces {
            let offset = (at - outsecs[section].offset) as usize;
            occupied[section.index()][offset..offset + size as usize].fill(true);
        }
        for threads in [1, 2, 8] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            let gaps = bald_test_support_par::install(&pool, |par| jumbled_gaps(par, &pieces, &outsecs));
            let mut filled: Vec<Vec<bool>> = outsecs.iter().map(|section| vec![false; section.size as usize]).collect();
            for &(section, offset, length) in gaps.iter().flatten() {
                for byte in &mut filled[section.index()][offset as usize..(offset + length) as usize] {
                    assert!(!*byte, "gap filled twice");
                    *byte = true;
                }
            }
            for (filled, occupied) in filled.iter().zip(&occupied) {
                assert!(filled.iter().zip(occupied).all(|(filled, occupied)| *filled != *occupied));
            }
            assert!(
                bald_test_support_par::install(&pool, |par| jumbled_gaps(par, &[], &outsecs)).iter().all(Vec::is_empty)
            );
        }
    }

    #[test]
    fn chunked_gaps_match_the_serial_scan() {
        let outsecs = sections(&[40_000, 3, 900_000, 64]);
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move |bound: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % bound
        };
        let mut pieces = Vec::new();
        for (index, section) in outsecs.iter().enumerate() {
            let id = OutputSectionId::from_usize_unchecked(index);
            for _ in 0..section.size / 40 {
                let at = next(section.size);
                let size = next(64).min(section.size - at);
                pieces.push((section.offset + at, size, id));
            }
        }
        pieces.sort_unstable();
        let mut expected = serial(&pieces, &outsecs);
        let mut actual: Vec<_> = bald_test_support_par::par(|par| jumbled_gaps(par, &pieces, &outsecs)).concat();
        expected.sort_unstable_by_key(|&(s, at, len)| (s.index(), at, len));
        actual.sort_unstable_by_key(|&(s, at, len)| (s.index(), at, len));
        assert!(!expected.is_empty());
        assert!(expected == actual);
    }
}
