//! LoongArch linker relaxation: the section-shrinking rewrites mold performs.
//!
//! GCC and LLVM emit the longest form of every address computation and call
//! and mark the pieces the linker may shorten with `R_LARCH_RELAX`; once
//! addresses are known, the planner deletes the instructions a target in
//! range no longer needs:
//!
//! * `pcalau12i` + `addi.d` (`R_LARCH_PCALA_*`) becomes one `pcaddi` when the
//!   target is within ±2 MiB;
//! * `pcalau12i` + `ld.d` from the GOT (`R_LARCH_GOT_PC_*`) of an address
//!   known at link time becomes a `pcaddi` of the address, or — out of
//!   `pcaddi`'s reach but within ±2 GiB — keeps its length and computes the
//!   address with `addi.d` instead of loading it;
//! * `pcaddu18i` + `jirl` (`R_LARCH_CALL36`) becomes `b`/`bl` within ±128 MiB;
//! * a local-exec `lu12i.w`/`add.d $tp` pair disappears for a variable within
//!   2 KiB of the thread pointer;
//! * a TLS descriptor sequence loses its first instruction (kept descriptor,
//!   now `pcaddi`), its first two (initial-exec, or local-exec needing
//!   `lu12i.w`) or its first three (a small local-exec offset built by `ori`).
//!
//! `R_LARCH_ALIGN` is different: it marks `2^n - 4` bytes of `nop`s the
//! assembler put in front of an instruction that must be `2^n`-aligned, and
//! the linker *must* delete the surplus — relaxation enabled or not, as mold
//! does — since only the linker knows the final address.
//!
//! Every deletion sits at the offset of the relocation that asked for it,
//! which is also mold's convention: the instruction that follows moves into
//! its place, and the relocation writer recognises the rewrite by a deletion
//! starting exactly at the relocation's offset. The plan is taken once, on
//! the unrelaxed layout, as mold takes it: every range decision holds back
//! the margin bald-layout-relax-drift proves a distance can grow by, and the
//! relocation writer refuses a relaxed instruction whose target the final
//! layout put out of reach.

use anyhow::{Result, bail};
use bald_got_key::GotEntry;
use bald_got_types::GotTable;
use bald_reloc_records::Relocations;
use rayon::prelude::*;

use bald_elf_loongarch::{
    R_LARCH_ALIGN, R_LARCH_CALL30, R_LARCH_CALL36, R_LARCH_GOT_PC_HI20, R_LARCH_PCALA_HI20, R_LARCH_TLS_DESC_LD,
    R_LARCH_TLS_DESC_PC_HI20, R_LARCH_TLS_DESC_PC_LO12, R_LARCH_TLS_LE_ADD_R, R_LARCH_TLS_LE_HI20_R,
    R_LARCH_TLS_LE_LO12_R, rd, rj,
};
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR};
use bald_input_types::{FileId, FileRef, GlobalId, InputSectionId, InputSymbolId, SymbolId, SymbolValue};
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::{DROPPED, Deletions, EH_FRAME_SEC, MERGE_SEC, Placement, RebaseKind, SectionDels};
use bald_layout_relax_drift::{Drift, reaches};
use bald_layout_types::{GlobalSet, Layout};
use bald_reloc_scan_loongarch64::{
    TlsDescForm, pcrel_linktime_const, relaxable, relaxable_got_load, relaxable_pcala, tlsdesc_form,
};
use bald_resolve_types::{Definition, Resolution};
use bald_script_sections::Sections;

/// Distances a `pcalau12i` pair surely reaches whatever the page offsets
/// of both ends: its page delta is 20 bits signed, of the target plus
/// 0x800 (the low part's sign extension).
const PCALA_REACH: (i64, i64) = (-(1 << 31) + 0x800, (1 << 31) - 0x1800);

#[derive(Clone, Copy)]
pub struct RelaxInputs<'a, 'link> {
    files: &'a [FileRef<'link>],
    resolution: &'a Resolution<'link>,
    preemptible: Option<&'a GlobalSet>,
    global_flags: &'a [u8],
    shared: bool,
    /// Whether the optional relaxations run; `R_LARCH_ALIGN` always does.
    relax: bool,
    outsecs: &'a [OutputSection],
    placements: &'a [&'link mut [Placement]],
    values: &'a [&'link [SymbolValue]],
    symbol_flags: &'a [&'link [u8]],
    /// Set when the unrelaxed layout left eligible locals unvalued
    /// (`bald_layout_local_value`): a debug link's millions of `.L` labels,
    /// of which the plan reads only those code refers to.
    lazy_locals: Option<bald_layout_local_value::LocalLayout<'a, 'link>>,
    got: &'a GotTable,
    got_addr: u64,
    tp_addr: u64,
    drift: &'a Drift<'a>,
    /// Inputs lie in `--incremental` growth slots.
    incremental: bool,
}

impl<'a, 'link> RelaxInputs<'a, 'link> {
    fn from_layout(
        files: &'a [FileRef<'link>],
        resolution: &'a Resolution<'link>,
        layout: &'a Layout<'link>,
        relax: bool,
        drift: &'a Drift<'a>,
    ) -> Self {
        Self {
            files,
            resolution,
            preemptible: layout.dynamic.info.as_ref().map(|info| &info.metadata.preemptible),
            global_flags: &layout.relocations.global_flags,
            shared: layout.dynamic.shared,
            relax,
            outsecs: &layout.sections.outsecs,
            placements: &layout.sections.placements,
            values: &layout.symbols.values,
            symbol_flags: &layout.symbols.symbol_flags,
            lazy_locals: layout.symbols.lazy_locals.then_some(bald_layout_local_value::LocalLayout {
                placements: &layout.sections.placements,
                outsecs: &layout.sections.outsecs,
                merge: &layout.sections.merge,
                eh: &layout.synthetic.eh,
                eh_sec: layout.synthetic.eh_sec,
            }),
            got: &layout.synthetic.got,
            got_addr: layout.synthetic.got_addr,
            tp_addr: layout.synthetic.tp_addr,
            drift,
            incremental: layout.image.incremental.uses_slots(),
        }
    }
}

struct Section<'s, 'a, 'link> {
    inputs: &'s RelaxInputs<'a, 'link>,
    file: FileId,
    obj: &'s FileRef<'link>,
    values: &'s [SymbolValue],
    symbol_flags: &'s [u8],
    locals: Option<&'s bald_layout_local_value::LocalLayout<'a, 'link>>,
}

impl<'s, 'a, 'link> Section<'s, 'a, 'link> {
    /// Bind all symbol and placement lookups to the worker's file, and
    /// decide once whether this object needs eagerly assigned IFUNC values.
    fn for_file(inputs: &'s RelaxInputs<'a, 'link>, file: FileId) -> Self {
        let obj = &inputs.files[file.index()];
        Self {
            inputs,
            file,
            obj,
            values: inputs.values[file.index()],
            symbol_flags: inputs.symbol_flags[file.index()],
            locals: inputs.lazy_locals.as_ref().filter(|_| bald_layout_local_value::eligible(obj)),
        }
    }

    fn global_id(&self, sym: SymbolId) -> Option<GlobalId> {
        let slot = sym.index().checked_sub(self.obj.first_global)?;
        Some(self.inputs.resolution.file_globals[self.file.index()][slot])
    }

    /// Symbol `sym`'s value and flags, as assignment would have stored them.
    /// A layout that left an eligible input unvalued answers from its
    /// tables, as `bald_veneer_calls::symbol_value` does.
    fn value(&self, sym: SymbolId) -> Option<(SymbolValue, u8)> {
        use bald_input_types::symbol_flags::{DEFERRED, MERGE};
        let Some(&locals) = self.locals else {
            return Some((*self.values.get(sym.index())?, *self.symbol_flags.get(sym.index())?));
        };
        let merged = |file: usize, sym: SymbolId| {
            let object = &self.inputs.files[file];
            object.symbols.get(sym.index()).is_some_and(|symbol| symbol.sym_type() == bald_elf_types::STT_SECTION)
                && object.sym_real_section(sym.index()).is_some_and(|section| {
                    self.inputs.placements[file].get(section.index()).is_some_and(|p| p.out_sec == MERGE_SEC)
                })
        };
        if sym.index() < self.obj.first_global {
            self.obj.symbols.get(sym.index())?;
            let value = bald_layout_local_value::value(locals, self.file.index(), self.obj, sym.index());
            return Some((SymbolValue::resolved(value), u8::from(merged(self.file.index(), sym)) * MERGE));
        }
        let id = self.global_id(sym)?;
        let (global, value) = (&self.inputs.resolution.globals[id.index()], self.inputs.resolution.values.get(id));
        let deferred = value.resolved_value() == 0 && matches!(global.def, Definition::DeferredUndef);
        let merge = matches!(global.def, Definition::Section(r) if merged(r.file.index(), r.sym));
        Some((value, (u8::from(deferred) * DEFERRED) | (u8::from(merge) * MERGE)))
    }

    fn global(&self, sym: SymbolId) -> Option<Definition> {
        self.global_id(sym).map(|g| self.inputs.resolution.globals[g.index()].def)
    }

    fn interposable(&self, sym: SymbolId) -> bool {
        self.global_id(sym).is_some_and(|g| {
            matches!(self.inputs.resolution.globals[g.index()].def, Definition::Dynamic { .. })
                || self.inputs.preemptible.is_some_and(|p| p.contains(&g))
        })
    }

    fn descriptor_form(&self, sym: SymbolId) -> TlsDescForm {
        let global = self.global_id(sym);
        let target = bald_reloc_scan::target_of(global, InputSymbolId::new(self.file, sym));
        // Match scan/apply for undefined weak TLS supplied by the loader too.
        let loader_bound =
            global.is_some_and(|g| self.inputs.global_flags[g.index()] & bald_reloc_scan::GF_INTERPOSABLE != 0);
        tlsdesc_form(self.inputs.shared, loader_bound, self.inputs.got, target)
    }

    /// The symbol's address, when it is one relaxation may measure a
    /// distance to: placed in this output (a canonical PLT entry or copy
    /// counts, in an executable), not absolute — shrinking text moves code
    /// relative to an absolute address — and not linker-defined, whose value
    /// the layout finalizes after this plan.
    fn address(&self, sym: SymbolId) -> Option<u64> {
        let s = self.obj.symbols.get(sym.index())?;
        let (value, flags) = self.value(sym)?;
        if flags & bald_input_types::symbol_flags::MERGE != 0 {
            return None;
        }
        // A section symbol's offset into code moves as that code shrinks;
        // gas names code by labels, so leave the rare exception unrelaxed.
        if s.sym_type() == bald_elf_types::STT_SECTION
            && self
                .obj
                .sym_real_section(sym.index())
                .and_then(|section| self.obj.sections.get(section.index()))
                .is_some_and(|shdr| shdr.sh_flags & SHF_EXECINSTR != 0)
        {
            return None;
        }
        let placed = match self.global(sym) {
            None => !s.is_undef() && !s.is_abs(),
            Some(Definition::Section(r)) => !self.inputs.files[r.file.index()].symbols[r.sym.index()].is_abs(),
            Some(Definition::Common { .. }) => true,
            Some(Definition::Dynamic { .. }) => !self.inputs.shared,
            Some(_) => false,
        };
        if !placed || (self.inputs.shared && self.interposable(sym)) {
            return None;
        }
        value.get(flags)
    }

    /// How far into its own code section `sym` lies: the most it can move
    /// back by within its growth slot. Data does not shrink.
    #[inline(never)]
    fn code_offset(&self, sym: SymbolId) -> u64 {
        let Some((file, index)) = self.defining_symbol(sym) else { return 0 };
        let obj = &self.inputs.files[file];
        obj.sym_real_section(index)
            .and_then(|section| obj.sections.get(section.index()))
            .filter(|section| section.sh_flags & SHF_EXECINSTR != 0)
            .and_then(|_| obj.symbols.get(index))
            .map_or(0, |symbol| symbol.st_value)
    }

    /// The file and symbol table index of the section symbol `sym` names.
    fn defining_symbol(&self, sym: SymbolId) -> Option<(usize, usize)> {
        match self.global(sym) {
            None => Some((self.file.index(), sym.index())),
            Some(Definition::Section(r)) => Some((r.file.index(), r.sym.index())),
            Some(_) => None,
        }
    }

    /// The output section `sym` is defined in.
    #[cold]
    #[inline(never)]
    fn home(&self, sym: SymbolId) -> Option<usize> {
        let (file, index) = self.defining_symbol(sym)?;
        let section = self.inputs.files[file].sym_real_section(index)?;
        let placement = self.inputs.placements[file].get(section.index())?;
        placement.out_sec.output_section().map(|id| id.index())
    }

    fn tp_offset(&self, sym: SymbolId, addend: i64) -> Option<i64> {
        let (value, flags) = self.value(sym)?;
        let v = value.get(flags)?;
        Some(v.wrapping_add_signed(addend).wrapping_sub(self.inputs.tp_addr) as i64)
    }
}

/// A low can use an ADD in another section, even after a partial link.
/// Match the defining symbol and the ADD's destination register, not the
/// low addend: one base can serve several fields of the same object.
type TlsKey = ((usize, usize), u32);
type SectionKey = (usize, usize);

struct TlsSite {
    section: SectionKey,
    index: usize,
    part: TlsPart,
}

#[derive(Clone, Copy)]
enum TlsPart {
    /// A high or an ADD starts a new base, even when its companion is
    /// absent. Only a removable high records its paired ADD index.
    Base(Option<usize>),
    Low(bool),
}

type TlsEdits = std::collections::BTreeMap<SectionKey, Vec<usize>>;

/// GNU as can mark just the ADD after resolving branches across it.
/// Only remove a marked high and ADD together. Require the matching
/// register as well as the expression, so an unrelated high from an
/// adjacent input of an ld -r cannot authorize a deletion.
fn tls_sites(
    cx: &Section<'_, '_, '_>,
    shndx: usize,
    relas: Relocations<'_>,
    bytes: &[u8],
    out: &mut Vec<(TlsKey, TlsSite)>,
) {
    let mut sorted = Vec::new();
    let relas = relas.in_offset_order(&mut sorted);
    let word = |off: u64| {
        let start = usize::try_from(off).ok()?;
        Some(u32::from_le_bytes(bytes.get(start..)?.get(..4)?.try_into().ok()?))
    };
    let mut paired = None;
    for (i, r) in relas.iter().enumerate() {
        let kind = r.rtype();
        if paired == Some(i) || !matches!(kind, R_LARCH_TLS_LE_HI20_R | R_LARCH_TLS_LE_ADD_R | R_LARCH_TLS_LE_LO12_R) {
            continue;
        }
        let Some(w) = word(r.r_offset) else { continue };
        let sym = SymbolId::from_u32(r.sym());
        let Some(def) = cx.defining_symbol(sym) else { continue };
        let (reg, part) = if kind == R_LARCH_TLS_LE_LO12_R {
            (rj(w), TlsPart::Low(r.r_offset <= u64::from(u32::MAX) && relaxable(&relas, i)))
        } else {
            paired = (kind == R_LARCH_TLS_LE_HI20_R && relaxable(&relas, i)).then_some(i + 2).filter(|&j| {
                let Some(add) = relas.get(j) else { return false };
                add.rtype() == R_LARCH_TLS_LE_ADD_R
                    && add.r_offset <= u64::from(u32::MAX)
                    && r.r_offset.checked_add(4) == Some(add.r_offset)
                    && r.sym() == add.sym()
                    && r.r_addend == add.r_addend
                    && relaxable(&relas, j)
                    && word(add.r_offset).is_some_and(|a| rd(w) == rj(a) && rd(w) == rd(a))
                    && cx
                        .tp_offset(sym, r.r_addend)
                        .is_some_and(|v| reaches(v, cx.inputs.drift.tls_margin(), -2048, 2048))
            });
            (rd(w), TlsPart::Base(paired))
        };
        out.push(((def, reg), TlsSite { section: (cx.file.index(), shndx), index: i, part }));
    }
}

/// Each group is in input section and instruction order. A low before the
/// first ADD in its section can use any producer of this base. If they
/// disagree, keep them all: section placement isn't control flow.
fn tls_edits(sites: &[TlsSite], edits: &mut TlsEdits) {
    let groups = || sites.chunk_by(|a, b| a.section == b.section && matches!(b.part, TlsPart::Low(_)));
    let mut split = false;
    let mut shared = false;
    let mut retained = false;
    let mut candidate = false;
    for group in groups() {
        // ld -r can put a different sequence between two uses of the
        // same ADD. A later use need not belong to the nearest ADD.
        shared |= group.len() > 2;
        retained |= group.iter().any(|s| matches!(s.part, TlsPart::Low(false)));
        match group[0].part {
            TlsPart::Base(Some(_)) => candidate = true,
            TlsPart::Base(None) => retained = true,
            TlsPart::Low(_) => split = true,
        }
    }
    if !candidate || (split || shared) && retained {
        return;
    }
    for group in groups() {
        if !split && (group.len() == 1 || group.iter().any(|s| matches!(s.part, TlsPart::Low(false)))) {
            continue;
        }
        let first = &group[0];
        match first.part {
            TlsPart::Base(None) => continue,
            TlsPart::Base(Some(add)) => edits.entry(first.section).or_default().push(add),
            TlsPart::Low(_) => {}
        }
        edits.entry(first.section).or_default().extend(group.iter().map(|s| s.index));
    }
}

fn local_exec(par: &bald_par::Par, inputs: &RelaxInputs<'_, '_>) -> Result<TlsEdits> {
    let mut edits = TlsEdits::new();
    if !inputs.relax {
        return Ok(edits);
    }
    let files: Vec<Result<_>> =
        par.iter(inputs.files)
            .enumerate()
            .map(|(fi, obj)| {
                let cx = Section::for_file(inputs, FileId::from_usize_unchecked(fi));
                let mut sites = Vec::new();
                for (shndx, placement) in inputs.placements[fi].iter().enumerate() {
                    let Some(output) = placement.out_sec.output_section() else { continue };
                    if inputs.outsecs[output.index()].flags & SHF_EXECINSTR == 0 {
                        continue;
                    }
                    let relas = obj.relas_for(shndx)?;
                    if relas.iter().any(|r| {
                        matches!(r.rtype(), R_LARCH_TLS_LE_HI20_R | R_LARCH_TLS_LE_ADD_R | R_LARCH_TLS_LE_LO12_R)
                    }) {
                        tls_sites(&cx, shndx, *relas, obj.section_bytes(shndx)?, &mut sites);
                    }
                }
                Ok(sites)
            })
            .collect();
    let mut groups = std::collections::BTreeMap::<_, Vec<_>>::new();
    for file in files {
        for (key, site) in file? {
            groups.entry(key).or_default().push(site);
        }
    }
    for sites in groups.values() {
        tls_edits(sites, &mut edits);
    }
    for indices in edits.values_mut() {
        indices.sort_unstable();
    }
    Ok(edits)
}

/// Plan one executable section, in output section `osec` at the unrelaxed
/// address `base`.
fn plan_section(
    cx: &Section<'_, '_, '_>,
    shndx: usize,
    relas: &Relocations<'_>,
    bytes: &[u8],
    (osec, base): (usize, u64),
    tls: &[usize],
) -> Result<Option<SectionDels>> {
    let inputs = cx.inputs;
    let mut sorted = Vec::new();
    let relas =
        &if cx.obj.section_features.relocations_are_ordered() && cx.obj.sections[shndx].sh_flags & SHF_ALLOC != 0 {
            *relas
        } else {
            relas.in_offset_order(&mut sorted)
        };
    let mut dels: Vec<(u32, u32)> = Vec::new();
    let mut rebase: Vec<(u32, RebaseKind)> = Vec::new();
    let mut deleted = 0u64;
    let mut padding_end = 0u64;

    for (i, r) in relas.iter().enumerate() {
        let off = r.r_offset;
        let addend = r.r_addend;
        let rtype = r.rtype();
        let mut remove = |n: u64, deleted: &mut u64| {
            dels.push((off as u32, n as u32));
            *deleted += n;
        };
        if rtype == R_LARCH_ALIGN {
            // With a symbol the low byte of the addend is log2 of the
            // alignment and the rest the most padding to keep (0: no limit;
            // past it, none is kept, as in lld); without one it is the
            // padding, 2^n - 4 bytes.
            let max_skip = if r.sym() != 0 { (addend as u64) >> 8 } else { 0 };
            let alignment = if r.sym() != 0 {
                let addend = addend & 0xff;
                if !(2..64).contains(&addend) {
                    bail!("{}: section {shndx}: R_LARCH_ALIGN with invalid alignment 2^{addend}", cx.obj.name);
                }
                1u64 << addend
            } else {
                let a = (addend as u64).wrapping_add(4);
                if !a.is_power_of_two() || a < 4 {
                    bail!("{}: section {shndx}: R_LARCH_ALIGN with invalid padding {:#x}", cx.obj.name, addend);
                }
                a
            };
            // The padding, alignment - 4 bytes, must lie in the section
            // after the previous run.
            let end = off.checked_add(alignment - 4);
            if off < padding_end || end.is_none_or(|end| end > bytes.len() as u64) {
                bail!(
                    "{}: section {shndx}: R_LARCH_ALIGN at {off:#x} claims padding past the \
                     section or overlapping other padding",
                    cx.obj.name
                );
            }
            padding_end = end.unwrap_or(u64::MAX);
            if inputs.outsecs[osec].script_input_policy.subaligned() {
                continue;
            }
            // Where the padding starts once the deletions before it are
            // gone. The section keeps its address modulo its own alignment,
            // which covers this one, so the choice stands in the final
            // layout (see bald-layout-relax-drift).
            let p = base + off - deleted;
            let desired = p.next_multiple_of(alignment);
            let actual = p + alignment - 4;
            if desired > actual {
                bail!("{}: section {shndx}: misaligned R_LARCH_ALIGN padding", cx.obj.name);
            }
            if padding_end > u64::from(u32::MAX) && (desired != actual || max_skip != 0 && desired - p > max_skip) {
                bail!("{}: section {shndx}: relaxation padding exceeds 32 bits", cx.obj.name);
            }
            if max_skip != 0 && desired - p > max_skip {
                remove(alignment - 4, &mut deleted);
            } else if desired != actual {
                remove(actual - desired, &mut deleted);
            }
            continue;
        }
        if matches!(rtype, R_LARCH_TLS_LE_HI20_R | R_LARCH_TLS_LE_ADD_R | R_LARCH_TLS_LE_LO12_R) {
            if tls.binary_search(&i).is_ok() {
                if rtype == R_LARCH_TLS_LE_LO12_R {
                    rebase.push((off as u32, RebaseKind::LoongArchTp));
                } else {
                    remove(4, &mut deleted);
                }
            }
            continue;
        }
        if !inputs.relax || off > u64::from(u32::MAX) || !relaxable(relas, i) {
            continue;
        }
        let sym = SymbolId::from_u32(r.sym());
        // The distance to `target` on the unrelaxed layout — both ends
        // where it has them, since the target has not moved back by the
        // bytes deleted before it either — and how much it may grow by.
        let p = base + off;
        let before = deleted;
        let measure = |target: u64, code: Option<SymbolId>| {
            let margin = inputs.drift.margin(inputs.outsecs, osec, target, || cx.home(code?))?;
            // Growth slots can keep every input's base in place while the
            // later of the two ends moves back with the code deleted before
            // it in its own input.
            let margin = match inputs.incremental {
                true if target <= base => margin.saturating_add(code.map_or(0, |sym| cx.code_offset(sym))),
                true if target >= base + bytes.len() as u64 => margin.saturating_add(before),
                _ => margin,
            };
            Some((target.wrapping_sub(p) as i64, margin))
        };
        let dist = |cx: &Section| measure(cx.address(sym)?.wrapping_add_signed(addend), Some(sym));
        match rtype {
            R_LARCH_PCALA_HI20
                if relaxable_pcala(relas, i, bytes)
                    && dist(cx).is_some_and(|(d, m)| d & 3 == 0 && reaches(d, m, -(1 << 21), 1 << 21)) =>
            {
                remove(4, &mut deleted);
            }
            R_LARCH_CALL30 | R_LARCH_CALL36 => {
                let jirl =
                    bytes.get(off as usize + 4..off as usize + 8).map(|b| u32::from_le_bytes(b.try_into().unwrap()));
                if jirl.is_some_and(|j| rd(j) <= 1) && dist(cx).is_some_and(|(d, m)| reaches(d, m, -(1 << 27), 1 << 27))
                {
                    remove(4, &mut deleted);
                }
            }
            R_LARCH_GOT_PC_HI20 => {
                if relaxable_got_load(relas, i, bytes)
                    && pcrel_linktime_const(inputs.files, cx.obj, cx.file, inputs.resolution, inputs.preemptible, sym)
                    && let Some(target) = cx.address(sym)
                {
                    let distance = measure(target.wrapping_add_signed(addend), Some(sym));
                    if distance.is_some_and(|(d, m)| d & 3 == 0 && reaches(d, m, -(1 << 21), 1 << 21)) {
                        remove(4, &mut deleted);
                    } else if distance.is_none_or(|(d, m)| reaches(d, m, PCALA_REACH.0, PCALA_REACH.1)) {
                        rebase.push((off as u32, RebaseKind::LoongArchGotToAddi));
                    }
                }
            }
            R_LARCH_TLS_DESC_PC_HI20 => match cx.descriptor_form(sym) {
                TlsDescForm::Descriptor => {
                    let target = bald_reloc_scan::target_of(cx.global_id(sym), InputSymbolId::new(cx.file, sym));
                    let slot = inputs.got_addr + inputs.got.offset_of(GotEntry::TlsDesc(target))?;
                    if measure(slot.wrapping_add_signed(addend), None)
                        .is_some_and(|(d, m)| reaches(d, m, -(1 << 21), 1 << 21))
                    {
                        remove(4, &mut deleted);
                    }
                }
                TlsDescForm::InitialExec | TlsDescForm::LocalExec => remove(4, &mut deleted),
            },
            R_LARCH_TLS_DESC_PC_LO12 if cx.descriptor_form(sym) != TlsDescForm::Descriptor => {
                remove(4, &mut deleted);
            }
            R_LARCH_TLS_DESC_LD
                if cx.descriptor_form(sym) == TlsDescForm::LocalExec
                    && cx
                        .tp_offset(sym, addend)
                        .is_some_and(|v| v >= 0 && reaches(v, inputs.drift.tls_margin(), i64::MIN, 0x1000)) =>
            {
                remove(4, &mut deleted);
            }
            _ => {}
        }
    }
    if dels.is_empty() && rebase.is_empty() {
        return Ok(None);
    }
    if dels.iter().any(|&(off, size)| u64::from(off) + u64::from(size) > bytes.len() as u64) {
        bail!("{}: section {shndx}: relaxation deletion exceeds section size", cx.obj.name);
    }
    match sorted_plan(dels, rebase) {
        Some(dels) => Ok(Some(dels)),
        None => bail!("{}: section {shndx}: overlapping or overflowing relaxation deletions", cx.obj.name),
    }
}

/// A section's plan from its deletions and rebases in relocation order,
/// which need not be offset order: the plan's lookups binary-search both.
fn sorted_plan(mut dels: Vec<(u32, u32)>, rebase: Vec<(u32, RebaseKind)>) -> Option<SectionDels> {
    dels.sort_unstable();

    SectionDels::try_with_rebase(dels, rebase)
}

/// `plan` against the unrelaxed layout. `pinned`: a script or an address
/// option fixes where some sections go (see `Drift`).
pub fn plan_layout<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: &Layout<'link>,
    relax: bool,
    (pinned, script): ((bool, bool), Option<&Sections>),
) -> Result<Deletions> {
    let drift = Drift::of(layout, pinned, script);
    let inputs = RelaxInputs::from_layout(files, resolution, layout, relax, &drift);
    plan(par, inputs)
}

/// Plan every executable section of the link, once, on the unrelaxed layout.
fn plan(par: &bald_par::Par, inputs: RelaxInputs<'_, '_>) -> Result<Deletions> {
    let tls = local_exec(par, &inputs)?;
    let per_file: Vec<Result<Vec<(InputSectionId, SectionDels)>>> = par
        .iter(inputs.files)
        .enumerate()
        .map(|(fi, _)| {
            let cx = Section::for_file(&inputs, FileId::from_usize_unchecked(fi));
            let obj = cx.obj;
            let mut out = Vec::new();
            for (shndx, placement) in inputs.placements[fi].iter().enumerate() {
                if placement.out_sec == DROPPED || placement.out_sec == MERGE_SEC || placement.out_sec == EH_FRAME_SEC {
                    continue;
                }
                let osec = &inputs.outsecs[placement.out_sec.output_index()];
                if osec.flags & SHF_EXECINSTR == 0 {
                    continue;
                }
                let relas = obj.relas_for(shndx)?;
                if relas.is_empty() {
                    continue;
                }
                let bytes = obj.section_bytes(shndx)?;
                let at = (placement.out_sec.output_index(), osec.addr + placement.offset);
                if let Some(d) =
                    plan_section(&cx, shndx, relas, bytes, at, tls.get(&(fi, shndx)).map_or(&[], Vec::as_slice))?
                {
                    out.push((InputSectionId::from_usize_unchecked(fi, shndx), d));
                }
            }
            Ok(out)
        })
        .collect();
    let per_file = per_file.into_iter().collect::<Result<_>>()?;
    Ok(Deletions::from_files(per_file))
}

#[cfg(test)]
mod tests {
    use super::{RebaseKind, sorted_plan};

    #[test]
    fn relocations_out_of_offset_order_still_plan() {
        let plan = sorted_plan(
            vec![(8, 4), (0, 4)],
            vec![(24, RebaseKind::LoongArchGotToAddi), (16, RebaseKind::LoongArchGotToAddi)],
        )
        .unwrap();
        assert_eq!(plan.remap(12.into()).get(), 4);
        assert_eq!(plan.rebased(16), Some(RebaseKind::LoongArchGotToAddi));
        assert_eq!(plan.rebased(24), Some(RebaseKind::LoongArchGotToAddi));
        assert!(sorted_plan(vec![(0, 8), (4, 4)], Vec::new()).is_none());
    }
}
