use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_eh_frame_collect::parallel::collect_parallel;
use bald_eh_frame_collect::{CieIndex, Found, Rec, RecKind, collect_serial, walk};
use bald_eh_frame_read::{Endian, Entry};
use bald_eh_frame_runs::{live, relocs};
use bald_error::implementation::anyhow_context_message as context_error;
use bald_error::implementation::{integer_context as integer, message, missing};
use bald_got_key::GotTarget;
use bald_input_types::{FileId, FileRef, InputSectionId, ObjectFile, SymbolId};
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, Placement};
use bald_layout_script_types::{EhFrames, Frag};
use bald_parallel_write::prefetch_read;
use bald_reloc_records::Relocations;
use bald_resolve_types::Resolution;
use rayon::prelude::*;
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
    collect_inputs(par, diagnostics, files, resolution, placements, policy, &sections)
}

/// Use the unwind inputs gathered by the same pass that assigned EH_FRAME_SEC.
pub fn collect_inputs<'link>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    placements: &[&'link mut [Placement]],
    policy: bald_eh_frame_policy::Policy,
    sections: &[InputSectionId],
) -> Result<EhFrames> {
    // LLD's `.eh_frame_hdr` reserves a row for every FDE and its writer drops
    // repeated addresses, so it needs no layout proof of distinct addresses:
    // only GNU tables track their FDE coordinates while parsing.
    let track = policy.header && !policy.lld;
    let parsed: Vec<Result<Parsed<'link>>> = par
        .iter(sections)
        .map(|&section| parse_input(track, diagnostics, files, resolution, placements, section, policy))
        .collect();
    let Gathered { kept, records, unsorted, input, header } = gather(sections, parsed, track)?;
    let mut eh = if !bald_performance_policy::unwind::PRODUCTION.parallel_fragments(records) {
        collect_serial(sections, kept)?
    } else {
        collect_parallel(par, sections, &kept)?
    };
    describe(par, diagnostics, files, sections, policy, input, header, &mut eh)?;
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
    diagnostics.report_later();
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
/// The `.eh_frame` input sections of the link, in order.
pub fn input_sections(par: &bald_par::Par, placements: &[&mut [Placement]]) -> Vec<InputSectionId> {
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
        let position = (section.file().index() as u64) << 32 | section.section().index() as u64;
        diagnostics.warn_later(
            position,
            format_args!("error in {}(.eh_frame); no .eh_frame_hdr table will be created", obj.name),
        );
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

/// A run with a single unrelocated CIE and one local PC per FDE. The
/// input reader has already checked the encoding, ranges and row order.
/// As in the ordinary walk, prune the CIE when all its functions went.
fn local_records<'link>(run: &bald_input_types::LocalFrames<'link>, placed: &[Placement]) -> Parsed<'link> {
    let cie = run.cie;
    let mut out = Vec::with_capacity(1 + run.rows.len());
    out.push(Rec { in_off: 0, len: cie, payload: CieIndex(0), pc_enc: 0x1b, kind: RecKind::Cie });
    let mut in_off = cie;
    for &(target, end) in run.rows {
        if !placed.get(target as usize).is_some_and(|p| p.out_sec == DROPPED) {
            out.push(Rec { in_off, len: end - in_off, payload: CieIndex(0), pc_enc: 0x1b, kind: RecKind::Fde });
        }
        in_off = end;
    }
    let found = Found { cfi: true, ..Found::default() };
    if out.len() == 1 {
        return (Vec::new(), Vec::new(), found, None);
    }
    let key = CieKey { bytes: &run.data[..cie as usize], relocs: Vec::new(), opaque: None };
    (out, vec![key], found, None)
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
    if policy.lld && policy.header && !HEADER && obj.local_frames.is_some() {
        let data = obj.section_bytes(section.section().index())?;
        if let Some(run) = obj.frame_run(section.section().index(), data, relas) {
            return Ok(local_records(run, placements[section.file().index()]));
        }
    }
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
