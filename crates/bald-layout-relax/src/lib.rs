//! RISC-V relaxation removes unnecessary bytes: auipc+jalr becomes jal when
//! within ±1 MB, and `R_RISCV_ALIGN` padding shrinks to the minimum the
//! (now closer) alignment boundary needs. Only relocations the assembler
//! marked with a paired `R_RISCV_RELAX` may be touched.
//!
//! Address relaxations use `tp` or a defined `__global_pointer$` when the
//! target is within 2 KB. GP relaxation requires that symbol because startup
//! code must initialize the register; its absence is distinct from address 0.
//!
use anyhow::{Result, anyhow};
use bald_elf_types::{
    R_RISCV_ALIGN, R_RISCV_CALL, R_RISCV_CALL_PLT, R_RISCV_HI20, R_RISCV_LO12_I, R_RISCV_LO12_S, R_RISCV_PCREL_HI20,
    R_RISCV_PCREL_LO12_I, R_RISCV_PCREL_LO12_S, R_RISCV_RELAX, R_RISCV_TPREL_ADD, R_RISCV_TPREL_HI20,
    R_RISCV_TPREL_LO12_I, R_RISCV_TPREL_LO12_S, SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE,
};
use bald_input_types::{FileId, FileRef, InputSectionId, InputSymbolId, SectionFold, SymbolId, SymbolValue};
use bald_layout_builtin_step::relro::in_relro_for;
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::{DROPPED, Deletions, EH_FRAME_SEC, MERGE_SEC, Placement, RebaseKind, SectionDels};
use bald_layout_relax_drift::{Drift, reaches, realign::Realigned, tp_reachable};
use bald_layout_types::Layout;
use bald_reloc_records::Relocations;
use bald_resolve_types::{Definition, Resolution};
use bald_riscv_encoding::{absolute_or_tls, padding_alignment};
use bald_riscv_pcrel_pairs::collect_pcrel_rebases;
use bald_script_sections::Sections;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
fn relaxable(relas: &Relocations<'_>, i: usize) -> bool {
    relas.get(i + 1).is_some_and(|n| n.rtype() == R_RISCV_RELAX && n.r_offset == relas.at(i).r_offset)
}
#[cold]
fn padding_error(name: &str, offset: u64, reason: &str) -> anyhow::Error {
    anyhow!("{name}: R_RISCV_ALIGN at {offset:#x} has {reason} padding")
}
/// `gp` and `tp` as register numbers: the two bases a relaxed low part can
/// end up reading from.
const GP_REG: RebaseKind = RebaseKind::RiscvGp;
const TP_REG: RebaseKind = RebaseKind::RiscvTp;
/// Where a gp-relative access may point: the sections near `gp`, each with
/// the margin its distance to gp can drift by.
struct GpWindow {
    gp: Option<i64>,
    /// (start, end, margin) per allocated non-executable section near gp,
    /// in address order.
    secs: Vec<(u64, u64, i64)>,
    /// The script's own alignments in the section gp is anchored to.
    realigned: Realigned,
}
/// What gp follows as code shrinks.
struct Anchor {
    section: usize,
    /// By less than what gp can move relative to that section.
    slack: u64,
}
/// Identify the expression's section source, not the address at gp-0x800.
/// Script expressions retain their typed output owner, and absolute/unknown
/// expressions are conservative. GNU ld's default anchor is the start of
/// .sdata or without one the end of the file-backed data, unless both the
/// start of .data and 4 KiB before the end of the image are below it: then
/// the later of these two.
fn gp_owner(layout: &RelaxLayout<'_, '_>, gp: u64) -> Option<Anchor> {
    let outsecs = layout.outsecs;
    if let Some(global) = layout.resolution.lookup_idx(b"__global_pointer$")
        && let Some(owner) = layout.resolution.script_sections.as_ref().and_then(|s| s.get(&global))
    {
        return ((*owner as usize) < outsecs.len()).then_some(Anchor { section: *owner as usize, slack: 0 });
    }
    if layout.drift.pinned() {
        return None;
    }
    // An empty section (`as` always emits .data) owns no address to anchor gp.
    let named = |name: &[u8]| outsecs.iter().position(|s| s.name.as_ref() == name && s.size != 0);
    let sdata = named(b".sdata");
    if !layout.pcrel_gp {
        return sdata.map(|section| Anchor { section, slack: 0 });
    }
    let ahead = |i: usize| (i, outsecs[i].addr.wrapping_add(0x800));
    let image = || outsecs.iter().enumerate().filter(|(_, s)| takes_addresses(s));
    let data = named(b".data");
    // Any data from .data on may be the last file-backed.
    let file_backed = |s: &OutputSection| {
        s.size != 0
            && !s.is_nobits()
            && s.flags & (SHF_EXECINSTR | SHF_WRITE) == SHF_WRITE
            && data.is_none_or(|data| s.addr >= outsecs[data].addr)
    };
    let mut starts: Vec<_> = match sdata {
        Some(sdata) => vec![ahead(sdata)],
        None => {
            image().filter(|(_, s)| file_backed(s)).map(|(i, s)| (i, (s.addr + s.size).wrapping_add(0x800))).collect()
        }
    };
    let word = if layout.files.first().is_some_and(|file| file.elf32) { 4 } else { 8 };
    let last = image().max_by_key(|(_, s)| s.addr + s.size);
    let end = last.map(|(i, s)| (i, (s.addr + s.size).next_multiple_of(word).saturating_sub(0x800)));
    // Rounding the end to a word can give or take less than one.
    let rounding = last.filter(|&(i, _)| layout.moves_by(i) < word).map_or(0, |_| word);
    let mut owner = None;
    for (candidate, value) in starts.iter().copied().chain(data.map(ahead)).chain(end) {
        if value == gp {
            if owner.is_some_and(|prior| prior != candidate) {
                return None;
            }
            owner = Some(candidate);
        }
    }
    let ends = owner.is_some() && end == owner.map(|owner| (owner, gp));
    let empty = |name: &[u8]| outsecs.iter().position(|s| s.name.as_ref() == name && s.size == 0);
    let anchor = match owner {
        Some(section) if ends => Anchor { section, slack: rounding },
        // An empty .sdata after that data starts on its own alignment.
        Some(section) if sdata.is_none() && gp != ahead(section).1 => {
            let align = empty(b".sdata").map_or(1, |sdata| outsecs[sdata].align);
            Anchor { section, slack: if align > outsecs[section].align { align } else { 0 } }
        }
        Some(section) => Anchor { section, slack: 0 },
        // An empty .data or, without any data, the file-backed end: a place
        // after one section's end, where another starts.
        None => {
            let begin = gp.wrapping_sub(0x800);
            let (section, first) = image().find(|(_, s)| s.size != 0 && s.flags & SHF_TLS == 0 && s.addr == begin)?;
            let before = image().filter(|(_, s)| s.size != 0 && s.addr < begin).max_by_key(|(_, s)| s.addr);
            let before = before.filter(|&(i, _)| !layout.page_between(i, section));
            Anchor { section, slack: before.map_or(first.align, |(i, _)| layout.alignment_between(i, section)) }
        }
    };
    // One near enough to the first takes over as they drift apart. .sdata
    // stays past .data, so only the end's place among them can change.
    if ends {
        starts.extend(data.map(ahead));
    } else {
        starts = end.into_iter().collect();
    }
    let near = |value: u64, drift: u64| value.abs_diff(gp) < drift + rounding;
    let drifts = |&(rival, value): &(usize, u64)| {
        rival != anchor.section && near(value, layout.drift_between(anchor.section, rival))
    };
    // An empty one still has a place, in the same segment though none lists it.
    let beside = |name: &[u8]| {
        named(name).is_none()
            && empty(name).is_some_and(|i| near(ahead(i).1, layout.drift_between(anchor.section, anchor.section)))
    };
    (!starts.iter().any(drifts) && !(ends && (beside(b".data") || beside(b".sdata")))).then_some(anchor)
}
/// `.tbss` takes no address space: its range overlaps the sections after it.
fn takes_addresses(section: &OutputSection) -> bool {
    section.flags & SHF_ALLOC != 0 && !(section.flags & SHF_TLS != 0 && section.is_nobits())
}
impl GpWindow {
    /// Where a gp-relative access may point, and how much of the ±2 KB reach
    /// to leave unspent there.
    ///
    /// Deleting text bytes moves everything after the text down, and the
    /// alignment padding between two sections can then absorb a different
    /// number of bytes than it did before — so a symbol's distance to gp is
    /// only fixed if nothing realignable sits between the two. Inside the
    /// section gp is anchored to, that distance cannot move at all and the
    /// whole window is usable (but for a script's own alignments there,
    /// see `Realigned`), which matters: the anchor is deliberately
    /// 2 KB past the section's start, so its own contents sit at the very
    /// edge of the reach. Across a boundary, the sections in between can each
    /// give or take up to their alignment, and that much is held back. A
    /// page boundary — another segment, or the end of RELRO — can drift by
    /// more than the window, and so can anything a script or an address
    /// option pins; sections past one take no part.
    ///
    /// Only allocated, non-executable sections near gp take part: a place in
    /// code moves by the bytes deleted before it there. Code between data and
    /// gp only brings them closer, but counts for its alignment.
    fn new(layout: &RelaxLayout<'_, '_>) -> Self {
        let Some(gp) = layout.gp_addr else {
            return Self { gp: None, secs: Vec::new(), realigned: Realigned::default() };
        };
        let outsecs = layout.outsecs;
        let owner = gp_owner(layout, gp);
        let mut near: Vec<usize> = (0..outsecs.len())
            .filter(|&i| {
                let s = &outsecs[i];
                takes_addresses(s) && s.flags & SHF_EXECINSTR == 0 && s.addr < gp + 4096 && s.addr + s.size + 4096 > gp
            })
            .collect();
        near.sort_by_key(|&i| outsecs[i].addr);
        let drift = layout.drift;
        let secs = near
            .iter()
            .filter_map(|&i| {
                let s = &outsecs[i];
                let margin = match &owner {
                    Some(anchor) if anchor.section == i => anchor.slack,
                    // Only what the script puts right after the other follows it.
                    Some(anchor) if drift.pinned() => anchor.slack + drift.follows(outsecs, i, anchor.section)?,
                    _ if drift.pinned() => return None,
                    Some(anchor) => {
                        if layout.page_between(i, anchor.section) {
                            return None;
                        }
                        anchor.slack + layout.alignment_between(i, anchor.section)
                    }
                    // gp names no section start, or any near it: hold back
                    // every boundary the segment has, unless one of a page
                    // is among them, and the end's rounding to a word.
                    None if near.iter().any(|&other| layout.page_between(i, other)) => return None,
                    None => drift.segment_of(i).map(|seg| drift.segment_align(seg) + 8)?,
                };
                Some((s.addr, s.addr + s.size, margin as i64))
            })
            .collect();
        let realigned = owner.map_or_else(Realigned::default, |anchor| drift.realigned(outsecs, anchor.section, gp));
        Self { gp: Some(gp as i64), secs, realigned }
    }
    /// Is `values[sym] + addend` within reach of `gp` — the whole symbol,
    /// not just its first byte, and with its section's margin held back?
    fn reaches(
        &self,
        obj: &FileRef,
        values: &[SymbolValue],
        flags: &[u8],
        (sym, addend): (u32, i64),
        starts_section: impl FnOnce(u64) -> bool,
    ) -> bool {
        let Some(gp) = self.gp else { return false };
        let i = sym as usize;
        let Some(addr) = values.get(i).and_then(|value| value.get(*flags.get(i)?)) else {
            return false;
        };
        // An offset into a merged section names a piece placed on its own,
        // anywhere from the section's first.
        if addend != 0 && flags[i] & bald_input_types::symbol_flags::MERGE != 0 {
            return false;
        }
        let Some(&(start, _, margin)) = self.secs.iter().find(|&&(lo, hi, _)| addr >= lo && addr < hi) else {
            return false;
        };
        let margin = margin.max(self.realigned.margin(gp as u64, addr) as i64);
        let size = obj.symbols.get(i).map_or(0, |s| s.st_size) as i64;
        let v = (addr as i64).wrapping_add(addend).wrapping_sub(gp);
        v.saturating_sub(margin) >= -2048
            && v.saturating_add(size + margin) <= 2047
            // A label past the last byte of the section before (crtbegin's
            // `__TMC_LIST__`) moves with that section, not this one.
            && (addr != start || size != 0 || starts_section(start))
    }
}
/// The unrelaxed layout the plan is measured on.
#[derive(Clone, Copy)]
pub struct RelaxLayout<'a, 'link> {
    files: &'a [FileRef<'link>],
    resolution: &'a Resolution<'link>,
    outsecs: &'a [OutputSection],
    placements: &'a [&'link mut [Placement]],
    values: &'a [&'link [SymbolValue]],
    symbol_flags: &'a [&'link [u8]],
    /// Off: plan only the mandatory `R_RISCV_ALIGN` deletions.
    relax: bool,
    incremental: bool,
    gp_addr: Option<u64>,
    /// GNU ld also points PC-relative accesses at gp; ld.lld only absolute.
    pcrel_gp: bool,
    rv32: bool,
    tp_addr: u64,
    /// Where RELRO ends, when the link has any: a page boundary.
    relro_end: Option<u64>,
    drift: &'a Drift<'a>,
    /// A shared library's PLT entry for (file, global offset): where a call
    /// to a preemptible export lands, as the relocation writer resolves it.
    plt: Option<&'a (dyn Fn(usize, usize) -> Option<u64> + Sync)>,
    /// Each file's sections ICF folded away or kept as a representative.
    icf: &'a [Vec<usize>],
    /// Each file's `$x<isa>` mapping symbols, built on its first compressible
    /// call: where `.option norvc` turned compression off (see `IsaMap`).
    isa: &'a [bald_par::Once<IsaMap>],
}

impl RelaxLayout<'_, '_> {
    /// Whether a page boundary keeps sections `a` and `b` apart: another
    /// segment, or the end of RELRO.
    fn page_between(&self, a: usize, b: usize) -> bool {
        let segment = self.drift.segment_of(a);
        let relro = |index: usize| self.relro_end.is_some_and(|end| self.outsecs[index].addr < end);
        segment.is_none() || segment != self.drift.segment_of(b) || relro(a) != relro(b)
    }

    /// What section `index` moves by a multiple of: its own alignment, or
    /// that of one before it, as only a greater one between changes how far
    /// what follows moves. (A page boundary starts afresh.)
    fn moves_by(&self, index: usize) -> u64 {
        let own = &self.outsecs[index];
        let before = |&(i, s): &(usize, &OutputSection)| {
            takes_addresses(s) && s.addr <= own.addr && !self.page_between(i, index)
        };
        self.outsecs.iter().enumerate().filter(before).map(|(_, s)| s.align).max().unwrap_or(1).max(own.align)
    }

    /// How much the boundaries between the starts of sections `a` and `b` can
    /// give or take: nothing where none is aligned to more than the lower of
    /// the two moves by.
    fn alignment_between(&self, a: usize, b: usize) -> u64 {
        let (first, second) = if self.outsecs[a].addr <= self.outsecs[b].addr { (a, b) } else { (b, a) };
        let (low, high) = (&self.outsecs[first], &self.outsecs[second]);
        let between = |s: &&OutputSection| takes_addresses(s) && s.addr > low.addr && s.addr <= high.addr;
        let largest = self.outsecs.iter().filter(between).map(|s| s.align).max().unwrap_or(0);
        if largest > self.moves_by(first) { largest } else { 0 }
    }

    /// Whether what starts where the empty section `empty` does still will
    /// after relaxation: none of it is aligned to more than that section is,
    /// and no page boundary or script comes in between.
    fn empty_stays_at(&self, empty: usize) -> bool {
        let section = &self.outsecs[empty];
        // RELRO ends before the first section that is not part of it, empty
        // or not: only one that may be part of it can stay behind.
        let may_be_relro = [false, true].into_iter().any(|lld| in_relro_for(section, true, lld));
        let placed = || self.outsecs.iter().enumerate().filter(|(_, s)| takes_addresses(s));
        let before = placed()
            .filter(|(_, s)| s.size != 0 && s.addr + s.size <= section.addr)
            .max_by_key(|(_, s)| s.addr + s.size);
        let Some((before, _)) = before.filter(|_| !self.drift.pinned()) else { return false };
        let segment = self.drift.segment_of(before);
        placed().filter(|(_, s)| s.addr == section.addr).all(|(i, s)| {
            // Only sections with contents belong to a segment.
            let together = if may_be_relro {
                !self.page_between(before, i)
            } else {
                segment.is_some() && segment == self.drift.segment_of(i)
            };
            s.align <= section.align && (s.size == 0 || together)
        })
    }

    /// By less than what the distance between sections `a` and `b` can change.
    fn drift_between(&self, a: usize, b: usize) -> u64 {
        match self.drift.segment_of(a).filter(|_| !self.page_between(a, b)) {
            Some(segment) => self.drift.segment_align(segment),
            None => self.drift.across(),
        }
    }
}

/// An object's ISA mapping symbols as (section, offset, has C), sorted;
/// empty when every one allows compressed instructions.
type IsaMap = Box<[(u32, u64, bool)]>;

#[cold]
#[inline(never)]
fn isa_map(obj: &FileRef<'_>) -> IsaMap {
    // Most objects name no ISA at all: one search of the string table
    // spares reading every local's name.
    if memchr::memmem::find(obj.strtab, b"$xrv").is_none() {
        return Box::default();
    }
    let mut map = Vec::new();
    let mut restricted = false;
    for (index, symbol) in obj.symbols.iter().enumerate().take(obj.first_global) {
        let name = obj.sym_name(symbol);
        // Plain `$x` (LLVM: `$x.N`) keeps the file's own ISA.
        let Some(isa) = name.strip_prefix(b"$x").filter(|isa| isa.starts_with(b"rv")) else { continue };
        let Some(section) = obj.sym_real_section(index) else { continue };
        let rvc = isa_has_compressed(isa);
        restricted |= !rvc;
        map.push((section.index() as u32, symbol.st_value, rvc));
    }
    if !restricted {
        return Box::default();
    }
    map.sort_unstable();
    map.into_boxed_slice()
}

/// Whether an ISA string (`rv64i2p1_m2p0_a2p1_c2p0_zicsr2p0`) has the C
/// extension or Zca, which holds `c.j`.
fn isa_has_compressed(isa: &[u8]) -> bool {
    let mut segments = isa.split(|&byte| byte == b'_');
    let base = segments.next().unwrap_or_default();
    let letters = base.get(4..).unwrap_or_default();
    letters.contains(&b'c')
        || segments.any(|segment| {
            let (name, rest) = if segment.first() == Some(&b'c') {
                (&segment[..1], &segment[1..])
            } else if segment.starts_with(b"zca") {
                (&segment[..3], &segment[3..])
            } else {
                return false;
            };
            !name.is_empty() && rest.first().is_none_or(u8::is_ascii_digit)
        })
}

/// Whether each global's address moves with the section it lies in, so that
/// the drift bounds hold for it. An absolute symbol stays put, and a
/// linker-defined one is only finalized with the relaxed layout; mold leaves
/// both unrelaxed too.
fn movable_globals(par: &bald_par::Par, layout: &RelaxLayout<'_, '_>) -> Vec<bool> {
    par.iter(&layout.resolution.globals)
        .map(|global| match global.def {
            Definition::Section(r) => !layout.files[r.file.index()].symbols[r.sym.index()].is_abs(),
            Definition::Common { .. } | Definition::Dynamic { .. } => true,
            Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::DiscardedCommon { .. } => false,
        })
        .collect()
}

/// `plan` against the unrelaxed layout. `pinned`: whether a script or an
/// address option, and whether such an option, fixes where some sections go
/// (see `Drift`). Without `relax`
/// (--no-relax) only `R_RISCV_ALIGN` padding shrinks.
pub fn plan_layout<'link>(
    par: &bald_par::Par,
    (files, resolution): (&[FileRef<'link>], &Resolution<'link>),
    layout: &Layout<'link>,
    (pinned, relax, script): ((bool, bool), bool, Option<&Sections>),
    plt: Option<&(dyn Fn(usize, usize) -> Option<u64> + Sync)>,
    folds: &[SectionFold],
) -> anyhow::Result<Deletions> {
    let drift = Drift::of(layout, pinned, script);
    let mut icf = vec![Vec::new(); if folds.is_empty() { 0 } else { files.len() }];
    for fold in folds {
        for id in [fold.removed(), fold.representative()] {
            if let Some(sections) = icf.get_mut(id.file().index()) {
                sections.push(id.section().index());
            }
        }
    }
    let isa = (0..if relax { files.len() } else { 0 }).map(|_| bald_par::Once::new()).collect::<Vec<_>>();
    let layout = RelaxLayout {
        files,
        resolution,
        outsecs: &layout.sections.outsecs,
        placements: &layout.sections.placements,
        values: &layout.symbols.values,
        symbol_flags: &layout.symbols.symbol_flags,
        relax,
        incremental: layout.image.incremental.uses_slots(),
        gp_addr: layout.synthetic.gp_addr.filter(|_| relax),
        pcrel_gp: !layout.target.lld,
        rv32: layout.target.arch.is_32bit(),
        tp_addr: layout.synthetic.tp_addr,
        relro_end: (layout.dynamic.relro_size != 0).then(|| layout.dynamic.relro_addr + layout.dynamic.relro_size),
        drift: &drift,
        plt,
        icf: &icf,
        isa: &isa,
    };
    plan(par, layout)
}

/// Plan every executable section's deletions once, on the unrelaxed layout
/// (see the module comment).
fn plan(par: &bald_par::Par, layout: RelaxLayout<'_, '_>) -> anyhow::Result<Deletions> {
    let files = layout.files;
    let gp = GpWindow::new(&layout);
    let movable = if layout.relax { movable_globals(par, &layout) } else { Vec::new() };
    // A page or less of surviving code cannot repay parallel planning.
    let code_bytes: u64 =
        layout.outsecs.iter().filter(|section| section.flags & SHF_EXECINSTR != 0).map(|section| section.size).sum();
    let files_per_task = if code_bytes <= 4096 || files.len() <= 4 {
        files.len().max(1)
    } else {
        // Match symbol assignment: batch small files without leaving
        // available workers idle solely because of a fixed batch size.
        (files.len() / rayon::current_num_threads()).clamp(1, 4)
    };
    let per_file: Vec<anyhow::Result<Vec<_>>> = par
        .iter(files)
        .with_min_len(files_per_task)
        .enumerate()
        .map(|(file_idx, obj)| {
            let mut sections = Vec::new();
            for (shndx, placement) in layout.placements[file_idx].iter().enumerate() {
                if placement.out_sec == DROPPED || placement.out_sec == MERGE_SEC || placement.out_sec == EH_FRAME_SEC {
                    continue;
                }
                let osec = &layout.outsecs[placement.out_sec.output_index()];
                if osec.flags & SHF_EXECINSTR == 0 {
                    continue;
                }
                let relas = obj.relas_for(shndx)?;
                if relas.is_empty() {
                    continue;
                }
                let section = Section {
                    layout: &layout,
                    gp: &gp,
                    movable: &movable,
                    file: FileId::from_usize_unchecked(file_idx),
                    obj,
                    shndx,
                    osec: placement.out_sec.output_index(),
                    base: osec.addr + placement.offset,
                };
                sections.push((section, relas));
            }
            let mut agree = Agreement::default();
            for (section, relas) in &sections {
                agree.tally(section, relas);
            }
            // Code ICF folded runs as another file's copy, which decides
            // its own relaxations: keep every part those copies touch.
            for &shndx in layout.icf.get(file_idx).map_or(&[][..], Vec::as_slice) {
                agree.veto(layout.values[file_idx], obj.relas_for(shndx)?);
            }
            // A different symbol plus an offset can still need the same LUI.
            // A matching high immediate can veto deletion, never authorize a rebase.
            agree.keep = agree.gp_lows.iter().filter(|(addr, _)| !agree.gp_ok(*addr)).map(|&(_, hi)| hi).collect();
            let mut out = Vec::new();
            for (section, relas) in &sections {
                if let Some(deletions) = section.plan(relas, &agree)? {
                    out.push((InputSectionId::from_usize_unchecked(file_idx, section.shndx), deletions));
                }
            }
            Ok(out)
        })
        .collect();
    // Preserve input-order errors and publication independently of scheduling.
    let per_file = per_file.into_iter().collect::<anyhow::Result<_>>()?;
    Ok(Deletions::from_files(per_file))
}

/// Agreement across every executable section of a file for absolute and TLS
/// relaxation. A high part may feed lows in hot/cold sections: removing it
/// requires rewriting every low, or an access would read a dead register.
#[derive(Default)]
struct Agreement {
    /// (all parts eligible, some HI20 seen), by unrelaxed address to include aliases.
    gp_syms: FxHashMap<u64, (bool, bool)>,
    gp_lows: Vec<(u64, u32)>,
    keep: FxHashSet<u32>,
    /// (all parts relaxable and in range, HI20 count, ADD count). A
    /// scheduler may interleave several symbols' high and add parts, so they
    /// are paired by symbol rather than assuming ADD is HI20+4.
    tls_syms: FxHashMap<u32, (bool, u32, u32)>,
}

fn high_part(addr: u64, addend: i64) -> u32 {
    bald_riscv_encoding::patch_hi20(0, addr.wrapping_add_signed(addend) as i32 as i64)
}

impl Agreement {
    fn gp_ok(&self, addr: u64) -> bool {
        self.gp_syms.get(&addr) == Some(&(true, true))
    }

    fn tally(&mut self, section: &Section<'_, '_, '_>, relas: &Relocations<'_>) {
        let layout = section.layout;
        let values = layout.values[section.file.index()];
        let gp = section.gp;
        if !layout.relax || !relas.iter().any(|rela| absolute_or_tls(rela.rtype())) {
            return;
        }
        for (i, r) in relas.iter().enumerate() {
            if gp.gp.is_some() && matches!(r.rtype(), R_RISCV_HI20 | R_RISCV_LO12_I | R_RISCV_LO12_S) {
                let ok =
                    relaxable(relas, i) && section.movable(r.sym() as usize) && section.gp_reaches(r.sym(), r.r_addend);
                let addr = values[r.sym() as usize].resolved_value();
                let entry = self.gp_syms.entry(addr).or_insert((true, false));
                entry.0 &= ok;
                entry.1 |= r.rtype() == R_RISCV_HI20;
                if r.rtype() != R_RISCV_HI20 {
                    self.gp_lows.push((addr, high_part(addr, r.r_addend)));
                }
            }
            let ok = match r.rtype() {
                // TLS local-exec: a `lui`, an `add tp`, and accesses. Within 2 KB
                // of tp the high/add instructions go and every access names `tp`.
                R_RISCV_TPREL_HI20 | R_RISCV_TPREL_ADD | R_RISCV_TPREL_LO12_I | R_RISCV_TPREL_LO12_S => {
                    relaxable(relas, i)
                        && tp_reachable(
                            values,
                            layout.symbol_flags[section.file.index()],
                            (layout.tp_addr, layout.drift.tls_margin()),
                            r.sym(),
                            r.r_addend,
                        )
                }
                _ => continue,
            };
            let e = self.tls_syms.entry(r.sym()).or_insert((true, 0, 0));
            e.0 &= ok;
            e.1 += u32::from(r.rtype() == R_RISCV_TPREL_HI20);
            e.2 += u32::from(r.rtype() == R_RISCV_TPREL_ADD);
        }
    }

    /// Leave unrelaxed every symbol `relas` accesses through a high or low
    /// part: a folded section and its representative execute one copy, so
    /// their files must agree, and only "unrelaxed" is decided per file.
    fn veto(&mut self, values: &[SymbolValue], relas: &Relocations<'_>) {
        for r in relas.iter().filter(|r| absolute_or_tls(r.rtype())) {
            let addr = values[r.sym() as usize].resolved_value();
            self.gp_syms.insert(addr, (false, true));
            if matches!(r.rtype(), R_RISCV_LO12_I | R_RISCV_LO12_S) {
                self.gp_lows.push((addr, high_part(addr, r.r_addend)));
            }
            self.tls_syms.insert(r.sym(), (false, 0, 0));
        }
    }
}

/// Number of bytes kept from the AUIPC/JALR pair.
#[derive(Clone, Copy)]
enum ShortCall {
    CompressedJump = 2,
    Jal = 4,
}

#[derive(Default)]
struct Cuts {
    ranges: Vec<(u32, u32)>,
    prefix: CutPrefix,
}

impl Cuts {
    fn delete_instruction(&mut self, site: u32) {
        self.ranges.push(self.prefix.delete(site, 4));
    }

    fn shorten_call(&mut self, site: u32, form: ShortCall) {
        self.ranges.push(self.prefix.shorten_call(self.ranges.len(), site, form));
    }

    fn align(&mut self, base: u64, off: u64, padding_end: u64, align: u64) -> Result<(), &'static str> {
        let previous_end = self.ranges.last().map_or(0, |&(site, size)| u64::from(site) + u64::from(size));
        let trim = self.prefix.align(base, off, padding_end, align, previous_end, |i| self.ranges.remove(i).1)?;
        if let Some(range) = trim {
            self.ranges.push(range);
        }
        Ok(())
    }
}

/// A prefix of the deletion log, summarized for the next relocation.
/// Only the last call since the last alignment is eligible for restoration.
#[derive(Default)]
struct CutPrefix {
    deleted: u64,
    last_call: Option<usize>,
}

impl CutPrefix {
    fn delete(&mut self, site: u32, size: u32) -> (u32, u32) {
        self.deleted += u64::from(size);
        (site, size)
    }

    fn shorten_call(&mut self, index: usize, site: u32, form: ShortCall) -> (u32, u32) {
        self.last_call = Some(index);
        let kept = form as u32;
        self.delete(site.saturating_add(kept), 8 - kept)
    }

    fn align(
        &mut self,
        base: u64,
        off: u64,
        padding_end: u64,
        align: u64,
        previous_end: u64,
        undo: impl FnOnce(usize) -> u32,
    ) -> Result<Option<(u32, u32)>, &'static str> {
        // An optional instruction may overlap the start of this
        // run; only the surviving suffix remains alignment padding.
        let start = previous_end.max(off);
        let available = padding_end.saturating_sub(start);
        let pos = base + start - self.deleted;
        let mut keep = pos.wrapping_neg() & (align - 1);
        // GAS can leave only four marked bytes for .balign 8 after
        // a switch to norvc. If shortening a call leaves a six-byte
        // gap, restore that call instead of consuming unmarked data.
        // Never undo a deletion across an earlier alignment.
        if let Some(index) = self.last_call.take()
            && keep > available
            && start == off
        {
            let restored = u64::from(undo(index));
            self.deleted -= restored;
            keep = keep.wrapping_sub(restored) & (align - 1);
        }
        if keep > available {
            return Err("insufficient");
        }
        if keep < available {
            if padding_end > u64::from(u32::MAX) {
                return Err("overflowing");
            }
            return Ok(Some(self.delete((start + keep) as u32, (available - keep) as u32)));
        }
        Ok(None)
    }
}

/// One executable input section being planned.
struct Section<'s, 'a, 'link> {
    layout: &'s RelaxLayout<'a, 'link>,
    gp: &'s GpWindow,
    movable: &'s [bool],
    file: FileId,
    obj: &'s FileRef<'link>,
    shndx: usize,
    /// Its output section, and its unrelaxed address.
    osec: usize,
    base: u64,
}

impl Section<'_, '_, '_> {
    /// Whether the code at `off` may be compressed: not under an
    /// `.option norvc` its mapping symbols record (GNU ld PR 34174).
    #[inline(never)]
    fn compressible_at(&self, off: u64) -> bool {
        let map = self.layout.isa[self.file.index()].get_or_init(|| isa_map(self.obj));
        let key = (self.shndx as u32, off);
        let at = map.partition_point(|&(section, offset, _)| (section, offset) <= key);
        at.checked_sub(1).map(|index| map[index]).filter(|&(section, ..)| section == key.0).is_none_or(|(.., rvc)| rvc)
    }

    /// See `movable_globals`.
    fn movable(&self, sym: usize) -> bool {
        let obj = self.obj;
        match sym.checked_sub(obj.first_global) {
            None => obj.symbols.get(sym).is_some_and(|s| !s.is_abs() && !s.is_undef()),
            Some(global) => {
                let g = self.layout.resolution.file_globals[self.file.index()][global];
                self.movable[g.index()]
            }
        }
    }

    /// Whether `sym + addend` stays within reach of gp (see `GpWindow`).
    fn gp_reaches(&self, sym: u32, addend: i64) -> bool {
        let file = self.file.index();
        let (values, flags) = (self.layout.values[file], self.layout.symbol_flags[file]);
        self.gp.reaches(self.obj, values, flags, (sym, addend), |start| self.lies_in_section_at(sym as usize, start))
    }

    /// Whether the output section `sym` is defined in starts at `start`, or
    /// is not told by its input section alone. An empty one there is not the
    /// section whose bytes are, and has to be sure to stay with it.
    #[cold]
    #[inline(never)]
    fn lies_in_section_at(&self, sym: usize, start: u64) -> bool {
        self.home(sym).is_none_or(|(.., home)| {
            let section = &self.layout.outsecs[home];
            section.addr == start && (section.size != 0 || self.layout.empty_stays_at(home))
        })
    }

    /// The file, input section and output section `sym` is defined in.
    #[cold]
    #[inline(never)]
    fn home(&self, sym: usize) -> Option<(usize, usize, usize)> {
        let (file, index) = self.defining_symbol(sym)?;
        let section = self.layout.files[file].sym_real_section(index)?.index();
        let id = self.layout.placements[file].get(section)?.out_sec.output_section()?;
        Some((file, section, id.index()))
    }

    /// The file and symbol table index of the section symbol `sym` names.
    fn defining_symbol(&self, sym: usize) -> Option<(usize, usize)> {
        let Some(global) = sym.checked_sub(self.obj.first_global) else {
            return Some((self.file.index(), sym));
        };
        let g = self.layout.resolution.file_globals[self.file.index()][global];
        match self.layout.resolution.globals[g.index()].def {
            Definition::Section(r) => Some((r.file.index(), r.sym.index())),
            Definition::Common { .. }
            | Definition::Dynamic { .. }
            | Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::DiscardedCommon { .. } => None,
        }
    }

    /// How far into its own input section `sym + addend` lies.
    #[inline(never)]
    fn input_offset(&self, sym: usize, addend: i64) -> u64 {
        self.defining_symbol(sym)
            .and_then(|(file, index)| self.layout.files[file].symbols.get(index))
            .map_or(0, |symbol| symbol.st_value)
            .saturating_add_signed(addend.max(0))
    }

    #[inline(never)]
    fn plan(&self, relas: &Relocations<'_>, agree: &Agreement) -> Result<Option<SectionDels>> {
        let layout = self.layout;
        let (obj, base) = (self.obj, self.base);
        let values = layout.values[self.file.index()];
        let gp = self.gp;
        let mut pairs = None;
        let mut sorted = Vec::new();
        let relas =
            &if obj.section_features.relocations_are_ordered() && obj.sections[self.shndx].sh_flags & SHF_ALLOC != 0 {
                *relas
            } else {
                relas.in_offset_order(&mut sorted)
            };
        let mut cuts = Cuts::default();
        // Low parts whose base register relaxation changed, with the
        // register: gp (x3) or tp (x4).
        let mut rebase: Vec<(u32, RebaseKind)> = Vec::new();
        let mut padding_end = 0u64;
        let section_size = obj.section_geometry(self.shndx).0;
        // Repeated accesses often name the same datum; retain one exact
        // symbol/addend result without building another index.
        let mut previous_reach = None;
        let mut gp_reaches = |symbol: u32, addend| {
            if let Some((previous_symbol, previous_addend, reachable)) = previous_reach
                && previous_symbol == symbol
                && previous_addend == addend
            {
                return reachable;
            }
            let reachable = gp.gp.is_some() && self.movable(symbol as usize) && self.gp_reaches(symbol, addend);
            previous_reach = Some((symbol, addend, reachable));
            reachable
        };
        let tls_ok = |sym: u32| agree.tls_syms.get(&sym).is_some_and(|&(ok, hi, add)| ok && hi != 0 && hi == add);
        for (i, rela) in relas.iter().enumerate() {
            let addr = || values[rela.sym() as usize].resolved_value();
            let needed = || agree.keep.contains(&high_part(addr(), rela.r_addend));
            let off = rela.r_offset;
            let site = || u32::try_from(off).map_err(|_| anyhow!("{}: relaxation offset exceeds 32 bits", obj.name));
            // A following high part can consult the pair index before the low part is visited.
            if layout.pcrel_gp && matches!(rela.rtype(), R_RISCV_PCREL_LO12_I | R_RISCV_PCREL_LO12_S) {
                site()?;
            }
            match rela.rtype() {
                R_RISCV_CALL | R_RISCV_CALL_PLT if layout.relax && relaxable(relas, i) => {
                    let symbol = SymbolId::from_u32(rela.sym());
                    let sym = symbol.index();
                    let moving = self.movable(sym);
                    let fixed = !moving
                        && bald_layout_relax_drift::fixed_target(
                            layout.files,
                            layout.resolution,
                            InputSymbolId::new(self.file, symbol),
                        );
                    let plt = layout.plt.filter(|_| sym >= obj.first_global);
                    let stub = plt.and_then(|plt| plt(self.file.index(), sym - obj.first_global));
                    let Some(value) = stub.or_else(|| {
                        (moving || fixed)
                            .then(|| {
                                if sym == 0 {
                                    Some(0)
                                } else {
                                    values
                                        .get(sym)
                                        .and_then(|value| value.get(layout.symbol_flags[self.file.index()][sym]))
                                }
                            })
                            .flatten()
                    }) else {
                        continue;
                    };
                    let target = (value as i64).wrapping_add(rela.r_addend) as u64;
                    let end = base + obj.sections[self.shndx].sh_size;
                    // A label where this section starts may be the last of the
                    // one before, and an addend may lead here from anywhere.
                    let home = || if stub.is_none() { self.home(sym) } else { None };
                    let here = (base..end).contains(&target)
                        && (target != base && rela.r_addend == 0
                            || home()
                                .is_some_and(|(file, section, _)| (file, section) == (self.file.index(), self.shndx)));
                    let Some(margin) = (if fixed {
                        Some(layout.drift.fixed_margin(layout.outsecs, self.osec, base + off))
                    } else if here {
                        Some(0)
                    } else {
                        let home = || home().map(|(.., home)| home);
                        layout.drift.margin(layout.outsecs, self.osec, target, home)
                    }) else {
                        continue;
                    };
                    // Growth slots can keep every input's base in place while
                    // the later of the two ends moves back with the code
                    // deleted before it in its own input: this call, whose
                    // deletions are planned already, or an earlier target,
                    // whose are at most its whole offset.
                    let margin = match layout.incremental && !here {
                        true if target <= base => margin.saturating_add(self.input_offset(sym, rela.r_addend)),
                        true if target >= end => margin.saturating_add(cuts.prefix.deleted),
                        _ => margin,
                    };
                    // Both ends where the unrelaxed layout has them: the
                    // target has not moved back by the bytes deleted before
                    // it either, and the drift bound is from there.
                    let d = (target as i64).wrapping_sub((base + off) as i64);
                    // Bytes deleted between the call and the symbol itself
                    // bring those two together, at most until the distance
                    // is the addend: it stays between what it is and that.
                    let reaches = |lo, hi| {
                        reaches(d, margin, lo, hi)
                            && (rela.r_addend == 0 || fixed || reaches(rela.r_addend, margin, lo, hi))
                    };
                    // `jalr zero` becomes `c.j`, and `jalr ra` RV32's `c.jal`.
                    let compressed = obj.e_flags & 1 != 0
                        && d & 1 == 0
                        && reaches(-2048, 2048)
                        && obj.section_bytes(self.shndx)?.get(off as usize + 4..off as usize + 8).is_some_and(|b| {
                            match u32::from_le_bytes(b.try_into().unwrap()) & 0xfff {
                                0x067 => true,
                                0x0e7 => layout.rv32,
                                _ => false,
                            }
                        })
                        && self.compressible_at(off);
                    let form = if compressed {
                        ShortCall::CompressedJump
                    } else if d & 1 == 0 && reaches(-(1 << 20), 1 << 20) {
                        ShortCall::Jal
                    } else {
                        continue;
                    };
                    cuts.shorten_call(site()?, form);
                }
                R_RISCV_TPREL_HI20 | R_RISCV_TPREL_ADD if tls_ok(rela.sym()) => cuts.delete_instruction(site()?),
                R_RISCV_TPREL_LO12_I | R_RISCV_TPREL_LO12_S if tls_ok(rela.sym()) => rebase.push((site()?, TP_REG)),
                // An absolute `lui`/`%lo` pair whose symbol sits in the
                // small-data window: the high part goes.
                R_RISCV_HI20 if agree.gp_ok(addr()) && !needed() => cuts.delete_instruction(site()?),
                R_RISCV_LO12_I | R_RISCV_LO12_S if agree.gp_ok(addr()) => rebase.push((site()?, GP_REG)),
                R_RISCV_PCREL_HI20
                    if gp.gp.is_some()
                        && layout.pcrel_gp
                        && relaxable(relas, i)
                        && gp_reaches(rela.sym(), rela.r_addend) =>
                {
                    if collect_pcrel_rebases(
                        relas,
                        (obj.symbols, obj.shndx_ext),
                        self.shndx,
                        off,
                        &mut pairs,
                        &mut rebase,
                        |low| gp_reaches(rela.sym(), rela.r_addend.wrapping_add(low)),
                    ) {
                        cuts.delete_instruction(site()?);
                    }
                }
                R_RISCV_ALIGN => {
                    let n = rela.r_addend as u64;
                    let Some(align) = padding_alignment(rela.r_addend, off, section_size) else {
                        return Err(padding_error(obj.name, off, "invalid"));
                    };
                    if off < padding_end {
                        return Err(padding_error(obj.name, off, "overlapping"));
                    }
                    padding_end = off + n;
                    if layout.outsecs[self.osec].script_input_policy.subaligned() {
                        continue;
                    }
                    cuts.align(base, off, padding_end, align).map_err(|reason| padding_error(obj.name, off, reason))?;
                }
                _ => {}
            }
        }
        let mut dels = cuts.ranges;
        if dels.is_empty() && rebase.is_empty() {
            return Ok(None);
        }
        dels.sort_unstable();

        if dels.iter().any(|&(off, size)| u64::from(off) + u64::from(size) > section_size) {
            return Err(anyhow!("{}: relaxation deletion exceeds section size", obj.name));
        }
        SectionDels::try_with_rebase(dels, rebase)
            .map(Some)
            .ok_or_else(|| padding_error(obj.name, 0, "overlapping or overflowing"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn repeated_alignment_restores_only_the_current_call_even_after_65536_cuts() {
        let mut cuts = Cuts::default();
        // Each group shortens three calls and deletes a non-call. With six
        // bytes of gap, the next boundary needs six bytes but only four
        // are marked. Undoing the third cut leaves two bytes to trim.
        for group in 0..=16_384u32 {
            let at = 38 * group;
            let old = cuts.ranges.len();
            for offset in [0, 8, 16] {
                cuts.shorten_call(at + offset, ShortCall::Jal);
            }
            cuts.delete_instruction(at + 24);
            let end = u64::from(at) + 38;
            cuts.align(0, end - 4, end, 8).unwrap();
            assert_eq!(&cuts.ranges[old..], &[(at + 4, 4), (at + 12, 4), (at + 24, 4), (at + 36, 2)]);
            assert_eq!(end - cuts.prefix.deleted, 24 * u64::from(group + 1));
            assert!(cuts.prefix.last_call.is_none());
        }
    }
}
