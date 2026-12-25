use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_eh_frame_collect::{CieIndex, Found, Rec, RecKind, cie_fragment, collect_serial, walk};
use bald_eh_frame_read::{Endian, Entry};
use bald_eh_frame_runs::{live, relocs};
use bald_error::implementation::anyhow_context_message as context_error;
use bald_error::implementation::{integer_context as integer, literal, message, missing, missing_message};
use bald_got_key::GotTarget;
use bald_input_types::{FileId, FileRef, InputSectionId, ObjectFile, SymbolId};
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, Placement};
use bald_layout_script_types::{EhFrameFragmentId, EhFrames, Frag, FragKind};
use bald_parallel_write::prefetch_read;
use bald_reloc_records::Relocations;
use bald_resolve_types::Resolution;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
/// Key identifying a CIE up to relocation: raw bytes plus resolved
/// relocation targets (e.g. the personality routine reference).
#[derive(PartialEq, Eq, Hash)]
struct CieKey<'link> {
    bytes: &'link [u8],
    opaque: Option<InputSectionId>,
    relocs: Vec<(u64, GotTarget, i64)>,
}
/// Records parse per section in parallel; CIE dedup, fragment order and
/// output offsets fold serially in input order, so the result matches a
/// sequential walk.
pub fn collect<'link>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    placements: &[&'link mut [Placement]],
) -> Result<EhFrames> {
    collect_with_policy(par, diagnostics, files, resolution, placements, Default::default())
}
pub fn collect_with_policy<'link>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    placements: &[&'link mut [Placement]],
    policy: bald_eh_frame_policy::Policy,
) -> Result<EhFrames> {
    let sections = input_sections(par, placements);
    // LLD's `.eh_frame_hdr` reserves a row for every FDE and its writer drops
    // repeated addresses, so it needs no layout proof of distinct addresses:
    // only GNU tables track their FDE coordinates while parsing.
    let track = policy.header && !policy.lld;
    let parsed: Vec<Result<Parsed<'link>>> = par
        .iter(&sections)
        .map(|&section| parse_input(track, diagnostics, files, resolution, placements, section, policy))
        .collect();
    let Gathered { kept, records, unsorted, input, header } = gather(&sections, parsed, track)?;
    let mut eh = if !bald_performance_policy::unwind::PRODUCTION.parallel_fragments(records) {
        collect_serial(&sections, kept)?
    } else {
        collect_parallel(par, &sections, kept)?
    };
    describe(par, diagnostics, files, &sections, policy, input, header, &mut eh)?;
    if !unsorted.is_empty() && !policy.lld {
        warn_about_hidden_records(diagnostics, files, &unsorted);
    }
    eh.unsorted = unsorted;
    Ok(eh)
}

/// What the input sections have together.
struct Gathered<'link> {
    /// The records of each section.
    kept: Vec<(Vec<Rec>, Vec<CieKey<'link>>)>,
    /// Their number.
    records: usize,
    /// The sections whose relocations were out of order or, in GNU mode, not all inside the records.
    unsorted: Vec<InputSectionId>,
    input: Found,
    /// The plan of the header, if the link tracks it.
    header: Option<Box<bald_eh_frame_policy::HeaderPlanBuilder>>,
}

fn gather<'link>(
    sections: &[InputSectionId],
    parsed: Vec<Result<Parsed<'link>>>,
    track: bool,
) -> Result<Gathered<'link>> {
    let mut header = track.then(Box::<bald_eh_frame_policy::HeaderPlanBuilder>::default);
    let mut input = Found::default();
    let mut unsorted = Vec::new();
    let mut records = 0;
    let mut kept = Vec::with_capacity(parsed.len());
    for (&section, parsed) in sections.iter().zip(parsed) {
        let (recs, keys, found, proof) = parsed?;
        if found.unsorted {
            unsorted.push(section);
        }
        input.cfi |= found.cfi;
        input.relative |= found.relative;
        input.opaque |= found.opaque;
        input.empty_target |= found.empty_target;
        if let (Some(header), Some(proof)) = (&mut header, proof) {
            header.append((*proof).finish());
        }
        records += recs.len();
        kept.push((recs, keys));
    }
    Ok(Gathered { kept, records, unsorted, input, header })
}

/// Warn once if a record follows a zero length, as `ld.lld -r` writes if crtend.o is not the last input: the link drops
/// it, since no unwinder reads past the zero. GNU ld warns too, but copies the whole section, which hides the records
/// of later files.
#[cold]
fn warn_about_hidden_records(diagnostics: &Diagnostics, files: &[FileRef<'_>], sections: &[InputSectionId]) {
    for section in sections {
        let obj = files[section.file().index()];
        let Ok(bytes) = obj.section_bytes(section.section().index()) else { continue };
        let endian = if obj.big_endian { Endian::Big } else { Endian::Little };
        let mut entries = bald_eh_frame_read::records(bytes, endian);
        if entries.any(|entry| matches!(entry, Ok(Entry::Terminator { .. })))
            && entries.any(|entry| matches!(entry, Ok(Entry::Record(_))))
        {
            diagnostics.warn(format_args!(
                "{}(.eh_frame): ignoring the records after a zero length, so their code cannot be unwound",
                obj.name
            ));
            return;
        }
    }
}

/// Everything about the output section but its records.
#[expect(clippy::too_many_arguments)]
fn describe(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    files: &[FileRef<'_>],
    sections: &[InputSectionId],
    policy: bald_eh_frame_policy::Policy,
    input: Found,
    header: Option<Box<bald_eh_frame_policy::HeaderPlanBuilder>>,
    eh: &mut EhFrames,
) -> Result<()> {
    if eh.size == 0
        && sections
            .iter()
            .any(|s| files[s.file().index()].section_bytes(s.section().index()).is_ok_and(|b| b.starts_with(&[0; 4])))
    {
        eh.size = 4;
    }
    // One cold header per input section: read them in parallel.
    eh.input_align_power = par
        .iter(sections)
        .map(|section| {
            files[section.file().index()].sections[section.section().index()].sh_addralign.max(1).trailing_zeros() as u8
        })
        .max()
        .unwrap_or(0);
    eh.input_type = if policy.lld {
        bald_elf_types::SHT_PROGBITS
    } else {
        sections
            .first()
            .map_or(bald_elf_types::SHT_PROGBITS, |s| files[s.file().index()].sections[s.section().index()].sh_type)
    };
    eh.header_implied = policy.implied;
    eh.input = bald_eh_frame_policy::input(usize::from(input.cfi), policy.lld);
    if input.opaque {
        eh.table = bald_eh_frame_policy::Table::Omit;
    } else if let Some(header) = header {
        bald_eh_frame_plan::plan(diagnostics, eh, *header);
    } else if policy.header {
        eh.count_estimated = true;
        eh.table = bald_eh_frame_policy::Table::Unique;
    }
    if input.relative {
        bald_eh_frame_convert::prepare(files, eh)?;
    }
    // The plan could not prove every FDE address distinct.
    let unproven = policy.header
        && eh.table == bald_eh_frame_policy::Table::All
        && eh.header_proof.as_ref().is_some_and(|proof| proof.exact);
    if policy.lld && (input.empty_target || unproven) && eh.table != bald_eh_frame_policy::Table::Omit {
        // An empty function starts where the next one does, and LLD writes
        // one `.eh_frame_hdr` row per address. Reserve a row for every FDE:
        // the writer drops the repeats and records the real count, so a
        // settled layout fits whatever the addresses alias, without a walk
        // of every FDE to count them first.
        eh.count_estimated = true;
        eh.table = bald_eh_frame_policy::Table::Unique;
    }
    Ok(())
}
type FragmentBuffer = Vec<Frag>;
// Inline the writer in the planner's scope. The proof captures the
// identical plan here and checks the writer separately against it.
macro_rules! with_plan {
    ($sections:expr, $plan:expr, $write:expr) => {
        $write
    };
}
struct SectionPlan {
    first: usize,
    out_off: u64,
    len: usize,
    /// Each CIE's canonical fragment and whether this section emits it.
    cies: Vec<(EhFrameFragmentId, bool)>,
}
/// The fragment list built in parallel: per-section counts, a serial plan
/// over CIEs only, then each section's fragments into its own slice.
fn collect_parallel<'link>(
    par: &bald_par::Par,
    sections: &[InputSectionId],
    parsed: Vec<(Vec<Rec>, Vec<CieKey<'link>>)>,
) -> Result<EhFrames> {
    struct Counts {
        fdes: usize,
        fde_bytes: u64,
        /// FDEs preceding each CIE, in record order.
        before_cies: Vec<usize>,
    }
    let counts: Vec<Counts> = (par.iter(&parsed))
        .map(|(recs, _)| {
            let mut counts = Counts { fdes: 0, fde_bytes: 0, before_cies: Vec::new() };
            for rec in recs {
                if rec.is_cie() {
                    counts.before_cies.push(counts.fdes);
                } else {
                    counts.fdes += 1;
                    counts.fde_bytes += u64::from(rec.len);
                }
            }
            counts
        })
        .collect();
    fn cie_key<'a, 'link>(keys: &'a [CieKey<'link>], rec: &Rec) -> Result<&'a CieKey<'link>> {
        keys.get(rec.payload.0 as usize).ok_or_else(|| missing("CIE record has no deduplication key"))
    }
    let chunk = parsed.len().div_ceil(rayon::current_num_threads() * 4).max(256);
    let chunk_firsts = par
        .chunks(&parsed, chunk)
        .enumerate()
        .map(|(index, part)| -> Result<FxHashMap<&CieKey<'link>, (usize, usize)>> {
            let mut firsts = FxHashMap::default();
            for (offset, (recs, keys)) in part.iter().enumerate() {
                let section = index * chunk + offset;
                for (ordinal, rec) in recs.iter().filter(|rec| rec.is_cie()).enumerate() {
                    firsts.entry(cie_key(keys, rec)?).or_insert((section, ordinal));
                }
            }
            Ok(firsts)
        })
        .collect::<Result<Vec<_>>>()?;
    let mut firsts: FxHashMap<&CieKey<'link>, (usize, usize)> = FxHashMap::default();
    for chunk_firsts in chunk_firsts {
        for (key, first) in chunk_firsts {
            firsts.entry(key).or_insert(first);
        }
    }
    let emitted: Vec<(Vec<usize>, u64)> = (par.iter(&parsed).enumerate())
        .map(|(section, (recs, keys))| -> Result<(Vec<usize>, u64)> {
            let (mut ordinals, mut bytes) = (Vec::new(), 0u64);
            for (ordinal, rec) in recs.iter().filter(|rec| rec.is_cie()).enumerate() {
                if firsts[cie_key(keys, rec)?] == (section, ordinal) {
                    ordinals.push(ordinal);
                    bytes += u64::from(rec.len);
                }
            }
            Ok((ordinals, bytes))
        })
        .collect::<Result<_>>()?;
    let mut starts = Vec::with_capacity(parsed.len());
    let (mut frag_count, mut size, mut fde_count) = (0usize, 0u64, 0usize);
    for (counts, (ordinals, bytes)) in counts.iter().zip(&emitted) {
        starts.push((frag_count, size));
        frag_count += counts.fdes + ordinals.len();
        size += counts.fde_bytes + bytes;
        fde_count += counts.fdes;
    }
    let fragment = |section: usize, ordinal: usize| -> Result<EhFrameFragmentId> {
        let (ordinals, _) = &emitted[section];
        let rank = ordinals.partition_point(|&emitted| emitted < ordinal);
        EhFrameFragmentId::try_from_usize(starts[section].0 + counts[section].before_cies[ordinal] + rank)
            .ok_or_else(|| missing("too many rebuilt .eh_frame records"))
    };
    let owners: FxHashMap<&CieKey<'link>, EhFrameFragmentId> = firsts
        .iter()
        .map(|(&key, &(section, ordinal))| Ok((key, fragment(section, ordinal)?)))
        .collect::<Result<_>>()?;
    let plans: Vec<SectionPlan> = par
        .iter(&parsed)
        .enumerate()
        .map(|(section, (recs, keys))| -> Result<SectionPlan> {
            let (ordinals, _) = &emitted[section];
            let cies = recs
                .iter()
                .filter(|rec| rec.is_cie())
                .enumerate()
                .map(|(ordinal, rec)| {
                    let emits = ordinals.binary_search(&ordinal).is_ok();
                    let idx = if emits { fragment(section, ordinal)? } else { owners[cie_key(keys, rec)?] };
                    Ok((idx, emits))
                })
                .collect::<Result<Vec<_>>>()?;
            Ok(SectionPlan {
                first: starts[section].0,
                out_off: starts[section].1,
                len: counts[section].fdes + ordinals.len(),
                cies,
            })
        })
        .collect::<Result<_>>()?;
    with_plan!(sections, (plans, frag_count, size, fde_count), {
        let mut frags = FragmentBuffer::with_capacity(frag_count);
        let mut rest = &mut frags.spare_capacity_mut()[..frag_count];
        let mut slots = Vec::with_capacity(plans.len());
        for plan in &plans {
            debug_assert_eq!(plan.first, frag_count - rest.len());
            let (head, tail) = rest.split_at_mut(plan.len);
            slots.push(head);
            rest = tail;
        }
        let written = par
            .into_iter(slots)
            .zip(sections)
            .zip(&parsed)
            .zip(&plans)
            .map(|(((slot, &section), (recs, _)), plan)| -> Result<()> {
                let (mut at, mut out_off, mut seen_cies) = (0usize, plan.out_off, 0usize);
                for rec in recs {
                    let kind = if rec.is_cie() {
                        let (_, emits) = plan.cies[seen_cies];
                        seen_cies += 1;
                        if !emits {
                            continue;
                        }
                        cie_fragment(rec)
                    } else {
                        // Only CIEs that precede an FDE can own it.
                        let cie = plan.cies[..seen_cies]
                            .get(rec.payload.0 as usize)
                            .map(|&(idx, _)| idx)
                            .ok_or_else(|| missing_message(format!("FDE at {}: CIE not found", rec.in_off)))?;
                        FragKind::Fde { cie, pc_enc: rec.pc_enc }
                    };
                    slot[at].write(Frag { section, in_off: rec.in_off, len: rec.len, out_off, kind });
                    at += 1;
                    out_off += u64::from(rec.len);
                }
                if at != slot.len() {
                    return Err(literal("rebuilt .eh_frame record count changed"));
                }
                Ok(())
            })
            .collect::<Vec<_>>();
        for result in written {
            result?;
        }
        // SAFETY: every section wrote exactly its planned slice (checked above),
        // and the slices partition the first `frag_count` elements.
        unsafe { frags.set_len(frag_count) };
        let mut eh = EhFrames { frags: std::sync::Arc::new(frags), size, fde_count, ..EhFrames::default() };
        if !eh.frags.is_empty() {
            eh.size += 4; // null terminator record
        }
        Ok(eh)
    })
}
/// The `.eh_frame` input sections of the link, in order.
fn input_sections(par: &bald_par::Par, placements: &[&mut [Placement]]) -> Vec<InputSectionId> {
    bald_parallel_write::par_flatten(
        par,
        par.into_iter(0..placements.len())
            .map(|file| {
                (placements[file].iter().enumerate())
                    .filter(|(_, placement)| placement.out_sec == EH_FRAME_SEC)
                    .map(|(shndx, _)| InputSectionId::from_usize_unchecked(file, shndx))
                    .collect()
            })
            .collect(),
    )
}

/// The records of one input section that stay. GNU ld keeps a section that it cannot parse whole.
fn parse_input<'link>(
    track: bool,
    diagnostics: &Diagnostics,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    placements: &[&'link mut [Placement]],
    section: InputSectionId,
    policy: bald_eh_frame_policy::Policy,
) -> Result<Parsed<'link>> {
    let obj = files[section.file().index()];
    match parse_tracked(track, files, resolution, placements, section, obj, policy) {
        Err(_) if !policy.lld => whole_section(diagnostics, obj, section, policy),
        other => other.map_err(|e| context_error(e, format!("{}: bad .eh_frame", obj.name))),
    }
}

#[cold]
fn whole_section<'link>(
    diagnostics: &Diagnostics,
    obj: &ObjectFile<'link>,
    section: InputSectionId,
    policy: bald_eh_frame_policy::Policy,
) -> Result<Parsed<'link>> {
    if policy.header && !policy.implied {
        diagnostics.warn(format_args!("error in {}(.eh_frame); no .eh_frame_hdr table will be created", obj.name));
    }
    let bytes = obj.section_bytes(section.section().index())?;
    Ok((
        vec![Rec { in_off: 0, len: u32::try_from(bytes.len())?, payload: CieIndex(0), pc_enc: 0, kind: RecKind::Cie }],
        vec![CieKey { bytes, relocs: Vec::new(), opaque: Some(section) }],
        Found { opaque: true, ..Found::default() },
        None,
    ))
}

/// [`parse_section`], with the plan of the header if the link tracks it.
fn parse_tracked<'link>(
    track: bool,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    placements: &[&'link mut [Placement]],
    section: InputSectionId,
    obj: &ObjectFile<'link>,
    policy: bald_eh_frame_policy::Policy,
) -> Result<Parsed<'link>> {
    if track {
        return parse_section::<true>(files, resolution, placements, section, obj, policy);
    }
    parse_section::<false>(files, resolution, placements, section, obj, policy)
}

/// Parse one `.eh_frame` section into records, in input order. Pure: touches
/// only this section, so sections can be parsed in parallel.
fn parse_section<'link, const HEADER: bool>(
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    placements: &[&'link mut [Placement]],
    section: InputSectionId,
    obj: &ObjectFile<'link>,
    policy: bald_eh_frame_policy::Policy,
) -> Result<Parsed<'link>> {
    let relas = obj.relas_for(section.section().index())?;
    let mut found = Found::default();
    let parse = |relas, found: &mut Found| {
        parse_records::<HEADER>(files, resolution, placements, section, relas, policy, found)
    };
    if let Some((recs, keys, proof)) = parse(relas, &mut found)? {
        return Ok((recs, keys, found, proof));
    }
    let sorted = sorted_relas(obj, section.section().index())?;
    found = Found { unsorted: true, ..Found::default() };
    let (recs, keys, proof) = parse(&Relocations::Full(&sorted), &mut found)?
        .ok_or_else(|| missing("sorted relocations read as unsorted"))?;
    Ok((recs, keys, found, proof))
}
type ParsedRecords<'link> = (Vec<Rec>, Vec<CieKey<'link>>, Option<Box<bald_eh_frame_plan::Tracker>>);
type Parsed<'link> = (Vec<Rec>, Vec<CieKey<'link>>, Found, Option<Box<bald_eh_frame_plan::Tracker>>);
const _: () = assert!(std::mem::size_of::<ParsedRecords<'static>>() <= 56);
const _: () = assert!(std::mem::size_of::<Parsed<'static>>() <= 64);
/// A relocation table for [`relocs`].
pub struct RelocOffsets<'a>(pub Relocations<'a>);
impl relocs::Offsets for RelocOffsets<'_> {
    #[inline]
    fn count(&self) -> usize {
        self.0.len()
    }
    #[inline]
    fn offset(&self, row: usize) -> u64 {
        self.0.at(row).r_offset
    }
}

/// What the record walk reads of an input section, its relocations and their symbols.
struct Source<'a, 'link> {
    files: &'a [FileRef<'link>],
    resolution: &'a Resolution<'link>,
    placements: &'a [&'link mut [Placement]],
    file: FileId,
    obj: &'a ObjectFile<'link>,
    file_placements: &'a [Placement],
    data: &'link [u8],
    relas: Relocations<'a>,
}
impl live::Targets for Source<'_, '_> {
    // Part of the loop in `walk::records`, its only caller.
    #[inline(always)]
    fn own(&self, symbol: u32) -> Option<bool> {
        let target = self.obj.sym_real_section(symbol as usize)?;
        Some(self.file_placements.get(target.index()).is_some_and(|p| p.out_sec == DROPPED))
    }
    #[inline]
    fn global(&self, symbol: u32) -> Option<bool> {
        let (target, _) = bald_eh_frame_policy::section_target(self.files, self.resolution, self.file, symbol)?;
        Some(self.placements[target.file().index()][target.section().index()].out_sec == DROPPED)
    }
    #[inline]
    fn absolute(&self, symbol: u32) -> bool {
        self.obj.symbols.get(symbol as usize).is_some_and(|s| s.is_abs())
    }
}

impl relocs::Offsets for Source<'_, '_> {
    #[inline]
    fn count(&self) -> usize {
        self.relas.len()
    }
    #[inline]
    fn offset(&self, row: usize) -> u64 {
        self.relas.at(row).r_offset
    }
}
impl<'link> walk::Input for Source<'_, 'link> {
    type Key = CieKey<'link>;
    #[inline]
    fn data(&self) -> &[u8] {
        self.data
    }
    #[inline]
    fn rela(&self, row: usize) -> bald_elf_abi::Rela {
        self.relas.at(row)
    }
    #[inline]
    fn undefined(&self, symbol: u32) -> bool {
        self.obj.symbols.get(symbol as usize).is_some_and(|s| s.is_undef())
    }
    #[inline]
    fn empty(&self, symbol: u32) -> bool {
        (self.obj.sym_real_section(symbol as usize))
            .is_some_and(|target| self.obj.sections[target.index()].sh_size == 0)
    }
    #[inline(always)]
    fn prefetch(&self, row: usize) {
        let target = |ahead: usize| self.obj.symbols.get(self.relas.get(row + ahead)?.sym() as usize);
        if let Some(sym) = target(16) {
            prefetch_read(sym);
        }
        if let Some(sym) = target(8)
            && let Some(placement) = self.file_placements.get(usize::from(sym.st_shndx))
        {
            prefetch_read(placement);
        }
    }
    fn key(&self, start: usize, end: usize, first: usize, last: usize) -> Result<CieKey<'link>> {
        let mut relocs = Vec::new();
        for r in &self.relas.slice(first..last) {
            let target = resolve_target(self.file, self.obj, self.resolution, r.sym())?;
            let record_offset = r
                .r_offset
                .checked_sub(u64::try_from(start).map_err(|e| integer(e, ".eh_frame offset exceeds u64"))?)
                .and_then(|offset| u32::try_from(offset).ok())
                .ok_or_else(|| missing(".eh_frame relocation offset exceeds u32"))?;
            let location = (u64::from(record_offset) << 32) | u64::from(r.rtype());
            relocs.push((location, target, r.r_addend));
        }
        Ok(CieKey { bytes: &self.data[start..end], relocs, opaque: None })
    }
}
/// The plan of `.eh_frame_hdr` watches every FDE that stays.
struct HeaderRows<'a, 'link> {
    context: bald_eh_frame_plan::Context<'a, 'link>,
    relas: &'a Relocations<'a>,
}
impl walk::Observer<HeaderRows<'_, '_>> for bald_eh_frame_plan::Tracker {
    #[inline(always)]
    fn fde(&mut self, rows: &HeaderRows<'_, '_>, fde: walk::Fde) {
        self.observe(
            &rows.context,
            fde.pc_start as u64,
            fde.pc_enc,
            fde.converted,
            fde.pc_rela,
            rows.relas,
            fde.first..fde.last,
            fde.extent,
        );
    }
}

/// `parse_section` over relocations in offset order, which the record walk
/// relies on: `None` if they turn out not to be.
fn parse_records<'link, const HEADER: bool>(
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    placements: &[&'link mut [Placement]],
    section: InputSectionId,
    relas: &Relocations<'_>,
    policy: bald_eh_frame_policy::Policy,
    found: &mut Found,
) -> Result<Option<ParsedRecords<'link>>> {
    let obj = files[section.file().index()];
    let data = obj.section_bytes(section.section().index())?;
    let file_placements: &[Placement] = &placements[section.file().index()][..];
    let source =
        Source { files, resolution, placements, file: section.file(), obj, file_placements, data, relas: *relas };
    let format = walk::Format { elf32: obj.elf32, big_endian: obj.big_endian, first_global: obj.first_global };
    let unsorted = found.unsorted;
    let (walked, proof) = if HEADER {
        let context = bald_eh_frame_plan::Context::new(files, resolution, placements, section, data, policy, unsorted);
        let mut tracker = Box::<bald_eh_frame_plan::Tracker>::default();
        (walk::records(&source, &HeaderRows { context, relas }, &mut *tracker, format, policy, found)?, Some(tracker))
    } else {
        (walk::records(&source, &(), &mut (), format, policy, found)?, None)
    };
    let Some(walk::Walked { records, keys, rows }) = walked else {
        return Ok(None);
    };
    // LLD splits `.eh_frame` into CIEs and FDEs up to a zero terminator and
    // rejects any relocation outside them: the terminator, or what follows
    // it, carries no record a relocation could belong to (GCC's
    // EH-garbage-collection probe writes `.long .L0` as the whole section).
    // GNU ld also refuses to parse such a section; see
    // clanker-docs/compatibility.md.
    let rest = &relas.slice(rows..);
    if !rest.is_empty() {
        if policy.lld {
            relocations_outside_records(obj.e_machine, rest)?;
        } else {
            // Look again in `warn_about_hidden_records`. A sorted table has the same rows.
            found.unsorted = true;
        }
    }
    Ok(Some((records, keys, proof)))
}

/// The LLD-mode refusal above, kept out of `parse_records`' code.
#[cold]
#[inline(never)]
fn relocations_outside_records(machine: u16, rest: &Relocations<'_>) -> Result<()> {
    // `as --relax` for SH also marks the end of the last record.
    let marker = |rtype| machine == bald_elf_types::EM_SH && bald_elf_sh4::relaxation_marker(rtype);
    if rest.iter().any(|r| r.rtype() != 0 && !marker(r.rtype())) {
        return Err(
            bald_error::message(bald_error_core::ErrorKind::InvalidInput, "relocation is not in any piece").into()
        );
    }
    Ok(())
}
/// Stable offset order for record walks on rewritten (unsorted) input.
pub fn sorted_relas(obj: &ObjectFile<'_>, shndx: usize) -> Result<Vec<bald_elf_abi::Rela>> {
    let mut sorted = obj.relas_for(shndx)?.to_vec();
    sorted.sort_by_key(|r| r.r_offset);
    Ok(sorted)
}
/// The relocations inside one record, out of its section's `sorted_relas`.
pub fn relas_for_frag<'r>(relas: &Relocations<'r>, frag: &Frag) -> Relocations<'r> {
    let start = frag.in_off as usize;
    let end = start + frag.len as usize;
    let lo = relas.partition_point(|r| (r.r_offset as usize) < start);
    let hi = relas.partition_point(|r| (r.r_offset as usize) < end);
    relas.slice(lo..hi)
}
fn resolve_target<'link>(
    file: FileId,
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    sym_idx: u32,
) -> Result<GotTarget> {
    let i = sym_idx as usize;
    if i >= obj.symbols.len() {
        return Err(message(format!("relocation references bad symbol index {i}")));
    }
    if i >= obj.first_global {
        Ok(GotTarget::global(resolution.file_globals[file.index()][i - obj.first_global]))
    } else {
        Ok(GotTarget::local(file, SymbolId::from_u32(sym_idx)))
    }
}
#[cfg(test)]
mod fragment_tests {
    use super::*;
    use bald_eh_frame_collect::retain_live_cies;
    fn cie(in_off: u32, len: u32, key: u32) -> Rec {
        Rec { in_off, len, payload: CieIndex(key), pc_enc: 0, kind: RecKind::Cie }
    }
    fn fde(in_off: u32, len: u32, cie_index: u32, pc_enc: u8) -> Rec {
        Rec { in_off, len, payload: CieIndex(cie_index), pc_enc, kind: RecKind::Fde }
    }
    fn key(bytes: &'static [u8]) -> CieKey<'static> {
        CieKey { bytes, opaque: None, relocs: Vec::new() }
    }
    fn parsed() -> Vec<(Vec<Rec>, Vec<CieKey<'static>>)> {
        vec![
            (vec![cie(0, 20, 0), fde(20, 24, 0, 0x1b), fde(44, 32, 0, 0x1b)], vec![key(b"cie-a")]),
            // A duplicate CIE, then a new one owning the last FDE.
            (
                vec![cie(0, 20, 0), fde(20, 24, 0, 0x1b), cie(44, 28, 1), fde(72, 16, 1, 0x03)],
                vec![key(b"cie-a"), key(b"cie-b")],
            ),
        ]
    }
    #[test]
    fn many_sections_deduplicate_across_chunks() {
        const KEYS: [&[u8]; 5] = [b"cie-a", b"cie-b", b"cie-c", b"cie-d", b"cie-e"];
        let build = || -> Vec<(Vec<Rec>, Vec<CieKey<'static>>)> {
            (0..2000usize)
                .map(|section| {
                    let (mut recs, mut keys, mut at) = (Vec::new(), Vec::new(), 0u32);
                    for cie_index in 0..1 + section % 3 {
                        recs.push(cie(at, 20, keys.len() as u32));
                        // Later sections introduce later keys.
                        keys.push(key(KEYS[(section / 400 + cie_index) % KEYS.len()]));
                        at += 20;
                        for _ in 0..section % 4 {
                            recs.push(fde(at, 24, cie_index as u32, 0x1b));
                            at += 24;
                        }
                    }
                    (recs, keys)
                })
                .collect()
        };
        let sections: Vec<_> = (0..2000).map(|file| InputSectionId::from_usize_unchecked(file, 1)).collect();
        let serial = collect_serial(&sections, build()).unwrap();
        let parallel = bald_test_support_par::par(|par| collect_parallel(par, &sections, build())).unwrap();
        let flat = |eh: &EhFrames| -> Vec<(usize, u32, u64, Option<usize>)> {
            eh.frags
                .iter()
                .map(|frag| {
                    let cie = match frag.kind {
                        FragKind::Cie { .. } => None,
                        FragKind::Fde { cie, .. } => Some(cie.index()),
                    };
                    (frag.section.file().index(), frag.in_off, frag.out_off, cie)
                })
                .collect()
        };
        assert_eq!(flat(&serial), flat(&parallel));
        assert_eq!((serial.size, serial.fde_count), (parallel.size, parallel.fde_count));
    }
    #[test]
    fn removed_cies_keep_dense_live_ownership_in_both_collectors() {
        let build = || {
            let mut records = vec![cie(0, 20, 0), cie(40, 20, 1), fde(60, 24, 1, 0x1b)];
            let mut keys = vec![key(b"dead"), key(b"live")];
            retain_live_cies(&mut records, &mut keys);
            vec![(records, keys)]
        };
        let sections = [InputSectionId::from_usize_unchecked(0, 1)];
        let parallel = bald_test_support_par::par(|par| collect_parallel(par, &sections, build())).unwrap();
        for output in [collect_serial(&sections, build()).unwrap(), parallel] {
            assert_eq!(output.frags.len(), 2);
            assert_eq!(output.frags[0].in_off, 40);
            assert_eq!(output.frags[1].in_off, 60);
            assert!(matches!(output.frags[1].kind, FragKind::Fde { cie, .. } if cie.index() == 0));
            assert_eq!(output.fde_count, 1);
        }
    }
    #[test]
    fn serial_and_parallel_fragment_lists_agree() {
        let sections = [InputSectionId::from_usize_unchecked(0, 3), InputSectionId::from_usize_unchecked(1, 5)];
        let serial = collect_serial(&sections, parsed()).unwrap();
        let parallel = bald_test_support_par::par(|par| collect_parallel(par, &sections, parsed())).unwrap();
        // File, input offset, length, output offset and owning CIE/encoding.
        type Flat = (usize, u32, u32, u64, Option<(usize, u8)>);
        let flat = |eh: &EhFrames| -> Vec<Flat> {
            eh.frags
                .iter()
                .map(|frag| {
                    let fde = match frag.kind {
                        FragKind::Cie { .. } => None,
                        FragKind::Fde { cie, pc_enc } => Some((cie.index(), pc_enc)),
                    };
                    (frag.section.file().index(), frag.in_off, frag.len, frag.out_off, fde)
                })
                .collect()
        };
        assert_eq!(flat(&serial), flat(&parallel));
        assert_eq!((serial.size, serial.fde_count), (parallel.size, parallel.fde_count));
        // Six fragments: the second section's first CIE deduplicates away.
        assert_eq!(serial.frags.len(), 6);
        assert_eq!(serial.fde_count, 4);
    }
}
