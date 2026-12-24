//! The relocation-scan loop every ELF target shares.
//!
//! The order of the loop's steps is part of the contract: demands are pushed
//! in relocation order (first occurrences decide the link-wide slot order),
//! and a relocation's checks run in a fixed order, so the first refusal a
//! malformed input meets is the same on every run.
use bald_got_key::{GotEntry, GotTarget};
pub mod demands;
use anyhow::Result;
use bald_eh_field::EhField;
use bald_elf_abi::Rela;
use bald_elf_types::SHF_ALLOC;
use bald_input_types::{FileId, GlobalId, InputSymbolId, ObjectFile, SectionRelocationId, SymbolId};
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC, ScanTargets};
use bald_layout_types::ImportKind;
use bald_reloc_records::Relocations;
use bald_reloc_scan::{
    GF_DYNAMIC, GF_INTERPOSABLE, GF_UNDEFINED_WEAK, ScanCommonInputs, ScanResult, absolute_global, absolute_pc_error,
    ifunc_target, pic_error, target_moves, target_of,
};
use bald_undefined_references::refused::Collector;
use demands::Demands;
use std::ops::Range;
/// What a target does with a reference to an STT_GNU_IFUNC symbol.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ifunc {
    /// Ask for its canonical stub and IRELATIVE slot, from every scanned
    /// section (debug sections included, for a target that scans them).
    Collect,
    /// The same, from allocated sections only.
    CollectAllocated,
    /// Refuse it: the target's psABI has no IRELATIVE for a loader to run a
    /// resolver with. The name is the target's, for the message.
    Refuse(&'static str),
}
/// Target scan hooks run in order: classify, absolute-site collection, resolves,
/// symbol lookup, IFUNC policy, then scan with the resolved Site.
pub trait RelocScan {
    /// What `classify` makes of a relocation type, for the later hooks.
    type Class: Copy;
    /// State `section` builds once per scanned section.
    type Section<'a>;
    /// Scan relocations of non-allocated (debug) sections too, which
    /// `classify` then sees with `alloc == false`. Otherwise those sections
    /// are skipped without reading their relocations.
    const DEBUG: bool = false;
    const IFUNC: Ifunc = Ifunc::Collect;
    /// Authenticated pointers call their resolver directly, without a canonical IPLT.
    #[inline(always)]
    fn collect_ifunc(&self, _class: Self::Class) -> bool {
        true
    }
    /// Per-section state, before the section's first relocation.
    fn section<'a>(&self, cx: &FileCx<'a>, shndx: usize, relas: &'a Relocations<'a>) -> Result<Self::Section<'a>>;
    /// The relocation class, None to skip, or an unconditional refusal.
    fn classify<const IFUNCS: bool>(&self, cx: &FileCx<'_>, rela: &Rela, alloc: bool) -> Result<Option<Self::Class>>;
    /// Is this an absolute pointer-sized word, whose site layout and the
    /// writers revisit for RELATIVE and symbolic dynamic relocations? Asked
    /// only in allocated sections.
    fn absolute(&self, class: Self::Class) -> bool;
    /// Whether scan can need the symbol; false skips its lookup.
    #[inline(always)]
    fn resolves(&self, _cx: &FileCx<'_>, _class: Self::Class) -> bool {
        true
    }
    /// Record what the relocation needs. Returns how many of the
    /// relocations that follow it it has consumed (a relaxed TLS sequence's
    /// call), which the loop then skips entirely.
    fn scan(
        &mut self,
        class: Self::Class,
        site: &Site<'_>,
        section: &mut Self::Section<'_>,
        out: &mut Demands,
    ) -> Result<usize>;
    /// Scan a `.eh_frame` section's relocations, which the loop otherwise
    /// leaves to the frame parser.
    #[inline]
    fn eh_frame(&mut self, _cx: &FileCx<'_>, _shndx: usize, _out: &mut Demands) -> Result<()> {
        Ok(())
    }
    #[inline]
    fn finish(&mut self, _cx: &FileCx<'_>, _out: &mut Demands) -> Result<()> {
        Ok(())
    }
}
/// The file being scanned, and the link-wide inputs.
#[derive(Clone, Copy)]
pub struct FileCx<'a> {
    pub common: &'a ScanCommonInputs<'a>,
    pub file: FileId,
    pub obj: &'a ObjectFile<'a>,
    /// The file's globals, by symbol index from `obj.first_global`.
    globals: &'a [GlobalId],
    /// Copies of `common`'s per-relocation inputs, one load closer.
    pub global_flags: &'a [u8],
    pub shared: bool,
    pub has_ifuncs: bool,
}
impl<'a> FileCx<'a> {
    #[inline]
    pub fn new(common: &'a ScanCommonInputs<'a>, file: FileId, obj: &'a ObjectFile<'a>) -> Self {
        FileCx {
            common,
            file,
            obj,
            globals: common.resolution.file_globals[file.index()],
            global_flags: common.global_flags,
            shared: common.shared,
            has_ifuncs: common.has_ifuncs,
        }
    }
    /// A strong undefined `--noinhibit-exec` or `--unresolved-symbols` let
    /// through: already reported, so PIC advice about it is noise (GNU ld PR 17847).
    #[cold]
    pub fn ignored_undefined(&self, global: Option<GlobalId>) -> bool {
        global.is_some_and(|g| self.common.resolution.globals[g.index()].strong_ref().is_some())
    }
    /// The global symbol `si` names: `None` for a local or an out-of-range
    /// index.
    #[inline(always)]
    pub fn global(&self, si: usize) -> Option<GlobalId> {
        // `globals` has one entry per symbol from `first_global` on, so its
        // bound is the symbol table's.
        let index = si.checked_sub(self.obj.first_global)?;
        self.globals.get(index).copied()
    }
    /// `global` if that global has `flag` set.
    #[inline(always)]
    pub fn with_flag<const FLAG: u8>(&self, global: Option<GlobalId>) -> Option<GlobalId> {
        global.filter(|g| self.global_flags[g.index()] & FLAG != 0)
    }
    /// glibc cannot apply a dynamic PC64 relocation to an x86-64 IFUNC.
    #[inline]
    pub fn x86_pc64_uses_plt(&self, opts: &bald_reloc_scan::X86ScanOptions<'_>, global: GlobalId) -> bool {
        opts.symbolic_ifuncs.is_some_and(|local| !local.contains(&global))
            && self.common.preemptible.contains(&global)
            && self.common.resolution.defined_ifunc(opts.files, global)
    }
    #[cold]
    fn symbol_name(&self, symbol: SymbolId) -> String {
        self.obj.sym_display_name(symbol.index()).into_owned()
    }
}
/// One relocation. Its symbol is looked up when asked for, not before: the
/// loop runs once per relocation, and what a target does not ask for (most
/// relocations need only part of it) must cost nothing.
///
/// Keep it in registers: pass it by value to helpers that are not inlined,
/// never by reference, or every relocation pays for spilling it.
#[derive(Clone, Copy)]
pub struct Site<'a> {
    pub cx: &'a FileCx<'a>,
    pub shndx: usize,
    /// The section's relocations, and this one's index among them.
    pub relas: &'a Relocations<'a>,
    pub index: usize,
    pub rela: &'a Rela,
    /// Whether the section is allocated (only targets that scan debug
    /// sections see `false`).
    pub alloc: bool,
}
impl Site<'_> {
    #[inline(always)]
    pub fn shared(&self) -> bool {
        self.cx.shared
    }
    /// The relocation's type as the object has it.
    #[inline(always)]
    pub fn rtype(&self) -> u32 {
        self.rela.rtype()
    }
    #[inline(always)]
    pub fn si(&self) -> usize {
        SymbolId::from_u32(self.rela.sym()).index()
    }

    /// The symbol's file-qualified identity.
    #[inline(always)]
    pub fn target(&self) -> InputSymbolId {
        InputSymbolId::new(self.cx.file, SymbolId::from_u32(self.rela.sym()))
    }

    /// The global the symbol names; `None` for a local.
    #[inline(always)]
    pub fn gidx(&self) -> Option<GlobalId> {
        self.cx.global(self.si())
    }

    /// The global's `GF_*` flags; 0 for a local.
    #[inline(always)]
    pub fn flags(&self) -> u8 {
        self.gidx().map_or(0, |g| self.cx.global_flags[g.index()])
    }

    /// Whether the symbol is a local `SHN_ABS` one: a fixed number.
    #[inline(always)]
    fn absolute_local(&self) -> bool {
        self.cx.obj.symbols.get(self.si()).is_some_and(|s| s.is_abs())
    }

    /// The global, if a shared library defines it.
    #[inline(always)]
    pub fn dso(&self) -> Option<GlobalId> {
        self.cx.with_flag::<GF_DYNAMIC>(self.gidx())
    }

    /// Refuse a local-dynamic offset in this module's TLS block (DTPREL,
    /// LDO) against a variable another module defines: it has no link-time
    /// value, and GNU ld refuses it ("unresolvable ... relocation").
    #[inline]
    pub fn module_tls_offset(&self, rtype: impl FnOnce() -> String) -> anyhow::Result<()> {
        match self.dso() {
            None => Ok(()),
            Some(_) => Err(Self::unresolvable_tls(self.cx.obj, self.target().sym, &rtype())),
        }
    }

    #[cold]
    #[inline(never)]
    fn unresolvable_tls(obj: &ObjectFile, symbol: SymbolId, rtype: &str) -> anyhow::Error {
        anyhow::anyhow!(
            "{}: unresolvable {rtype} relocation against symbol `{}`, a thread-local \
             another module defines: local-dynamic access needs one of this module's own",
            obj.name,
            bald_reloc_scan::symbol_name(obj, symbol.index())
        )
    }

    /// The global, if it is imported or an export the loader may preempt.
    #[inline(always)]
    pub fn interposable(&self) -> Option<GlobalId> {
        self.cx.with_flag::<GF_INTERPOSABLE>(self.gidx())
    }

    /// The GOT entry key for the symbol.
    #[inline(always)]
    pub fn got_target(&self) -> GotTarget {
        target_of(self.gidx(), self.target())
    }

    /// Does the target's address move with the load address?
    #[inline(always)]
    pub fn moves(&self) -> bool {
        target_moves(self.cx.obj, self.cx.global_flags, self.gidx(), self.target().sym)
    }

    #[inline(always)]
    pub fn symbol_name(&self) -> String {
        self.cx.symbol_name(self.target().sym)
    }

    #[inline(always)]
    pub fn section_bytes(&self) -> Result<&[u8]> {
        self.cx.obj.section_bytes(self.shndx)
    }

    /// Refuse a reference relative to the PC or to the GOT, bound locally,
    /// that a PIE or a shared library would resolve against an object's
    /// absolute symbol: it would land at the load address plus the value.
    /// lld refuses these ("cannot refer to absolute symbol"); `--defsym`
    /// values are left alone, as lld leaves script-defined ones. `name` is
    /// the target's relocation-name table.
    #[inline(always)]
    pub fn not_absolute(&self, name: fn(u32) -> String) -> Result<()> {
        let absolute = match self.gidx() {
            Some(g) => absolute_global(self.cx.global_flags[g.index()]),
            None => self.absolute_local(),
        };
        if self.cx.common.pic && absolute {
            return Err(absolute_pc_error(name, self.cx.obj, self.rtype(), self.si()));
        }
        Ok(())
    }

    /// `not_absolute`, and refuse too, in a shared library, a reference
    /// relative to the PC or to the GOT that names a symbol the loader may
    /// bind elsewhere: only a GOT slot or a PLT entry reaches that one, and
    /// a link-time offset would tie the code to this image's definition, or
    /// to nothing. lld refuses these ("recompile with -fPIC").
    #[inline(always)]
    pub fn not_preemptible(&self, name: fn(u32) -> String) -> Result<()> {
        self.pc_relative_dso(name).map(drop)
    }

    /// `not_preemptible`, then the global if a shared library defines it,
    /// from the one look at its flags.
    #[inline(always)]
    pub fn pc_relative_dso(&self, name: fn(u32) -> String) -> Result<Option<GlobalId>> {
        let Some(g) = self.gidx() else {
            if self.cx.common.pic && self.absolute_local() {
                return Err(absolute_pc_error(name, self.cx.obj, self.rtype(), self.si()));
            }
            return Ok(None);
        };
        let flags = self.cx.global_flags[g.index()];
        if self.cx.common.pic && absolute_global(flags) {
            return Err(absolute_pc_error(name, self.cx.obj, self.rtype(), self.si()));
        }
        if self.shared() && flags & (GF_INTERPOSABLE | bald_reloc_scan::GF_RELAXABLE) == GF_INTERPOSABLE {
            return Err(preemptible_error(name, self.cx.obj, self.rtype(), self.target().sym));
        }
        if self.cx.common.pic
            && !self.shared()
            && flags & (GF_INTERPOSABLE | GF_UNDEFINED_WEAK) == (GF_INTERPOSABLE | GF_UNDEFINED_WEAK)
        {
            return Err(pic_error(
                name,
                self.cx.obj,
                self.rtype(),
                self.si(),
                "cannot bind directly to a loader-bound weak symbol in a position-independent output",
            ));
        }
        Ok((flags & GF_DYNAMIC != 0).then_some(g))
    }

    /// Executable local-exec can bind its own TLS or a locally resolved weak.
    /// LLD rejects loader-bound weak references in PIE; imported definitions
    /// require a dynamic TLS access in either driver.
    #[inline(always)]
    pub fn local_exec(&self, name: fn(u32) -> String) -> Result<()> {
        if self.cx.common.lld && self.cx.common.pic && !self.cx.shared && self.interposable().is_some() {
            return Err(pic_error(
                name,
                self.cx.obj,
                self.rtype(),
                self.si(),
                "cannot bind to a preemptible thread-local in a PIE",
            ));
        }
        match self.dso() {
            Some(_) => Err(bald_reloc_scan::local_exec_error(name, self.cx.obj, self.rtype(), self.target().sym)),
            None => Ok(()),
        }
    }
}

#[cold]
#[inline(never)]
fn preemptible_error(name: fn(u32) -> String, obj: &ObjectFile, rtype: u32, symbol: SymbolId) -> anyhow::Error {
    pic_error(name, obj, rtype, symbol.index(), "cannot bind to a preemptible symbol in a shared library")
}

/// The [`RelocScan::eh_frame`] targets with a writable `.eh_frame`
/// relocation set share. The frame writer applies these itself and
/// `.eh_frame` is read-only, so none can become a dynamic relocation: as in
/// lld, a PIC output refuses an absolute pointer to anything that moves
/// ("recompile with -fPIC"), and a shared library a PC-relative one to a
/// preemptible symbol; an executable's import gets a canonical PLT entry or
/// a copy. `field` sorts the target's types; `name` names them.
///
/// Only globals are looked at: nearly every relocation names a local (an
/// FDE's function or LSDA), which the frame writer checks as it classifies
/// every field. Sixteen relocations are tested with one compare of their
/// largest `r_info`, whose high half carries the symbol.
///
/// Out of line: inlined into [`scan_sections`] it slowed the main loop more.
#[inline(never)]
pub fn scan_eh_frame(
    cx: &FileCx<'_>,
    shndx: usize,
    out: &mut Demands,
    name: fn(u32) -> String,
    field: impl Fn(u32) -> EhField,
) -> Result<()> {
    let mut section = EhSection::new(cx, shndx)?;
    let relas = section.relas();
    // Below this, `r_info` names a local symbol.
    let first_global = (cx.obj.first_global as u64) << 32;
    let mut scan = |range: std::ops::Range<usize>| -> Result<()> {
        for index in range {
            if relas.at(index).r_info >= first_global
                || cx.common.pic
                    && !cx.common.lld
                    && bald_eh_frame_policy::absolute_cfi(cx.obj.e_machine, relas.at(index).rtype())
            {
                let field = field(relas.at(index).rtype());
                section.relocation(index, field, name, out)?;
            }
        }
        Ok(())
    };
    let chunks = relas.len() / 16;
    for chunk in 0..chunks {
        let rela = relas.slice(chunk * 16..(chunk + 1) * 16);
        let largest = rela.iter().fold(0, |largest, rela| largest.max(rela.r_info));
        if largest >= first_global
            || cx.common.pic
                && !cx.common.lld
                && rela.iter().any(|r| bald_eh_frame_policy::absolute_cfi(cx.obj.e_machine, r.rtype()))
        {
            scan(chunk * 16..(chunk + 1) * 16)?;
        }
    }
    scan(chunks * 16..relas.len())
}

/// Keep both the relocation table and lazy conversion decisions attached to
/// the same input. Scanners may still skip batches before visiting a site.
pub struct EhSection<'a> {
    cx: &'a FileCx<'a>,
    shndx: usize,
    relas: &'a Relocations<'a>,
    relative_fields: bald_eh_frame_policy::ConvertedFields<'a>,
}
impl<'a> EhSection<'a> {
    #[inline]
    pub fn new(cx: &'a FileCx<'a>, shndx: usize) -> Result<Self> {
        let relative_fields = bald_eh_frame_policy::ConvertedFields::new(cx.obj, shndx);
        Ok(Self { cx, shndx, relas: cx.obj.relas_for(shndx)?, relative_fields })
    }
    #[inline]
    pub fn relas(&self) -> &'a Relocations<'a> {
        self.relas
    }

    /// One relocation that may need something. See [`scan_eh_frame`].
    #[cold]
    #[inline(never)]
    pub fn relocation(
        &mut self,
        index: usize,
        field: EhField,
        name: fn(u32) -> String,
        out: &mut Demands,
    ) -> Result<()> {
        let (cx, shndx, relas) = (self.cx, self.shndx, self.relas);
        let site = Site { cx, shndx, relas, index, rela: &relas.at(index), alloc: true };
        match field {
            EhField::Indirect if site.dso().is_some() => {
                if site.rela.r_addend == 0 {
                    out.got_address(&site);
                } else {
                    let id = SectionRelocationId::from_usize_unchecked(shndx, index);
                    out.got.push(GotEntry::AddrAt(cx.file, id));
                    if let Some(global) = site.interposable() {
                        out.import(global, ImportKind::Got);
                    }
                }
                Ok(())
            }
            EhField::Absolute | EhField::Indirect => {
                let common = cx.common;
                let pic = common.pic
                    && (common.lld || !self.relative_fields.contains(*site.rela, common.resolution, cx.globals)?);
                if pic && !cx.common.lld && bald_eh_frame_policy::absolute_cfi(cx.obj.e_machine, site.rtype()) {
                    if site.moves() || site.interposable().is_some() {
                        out.absolute.push(SectionRelocationId::from_usize_unchecked(shndx, index));
                        out.absolute_word(&site);
                    }
                    return Ok(());
                }
                out.absolute_field(&site, pic, name)
            }
            EhField::PcRelative => out.pc_relative(&site, name),
            EhField::Other => Ok(()),
        }
    }
}

/// Scan one file: what its relocations need from the link.
#[inline]
pub fn scan_file<A: RelocScan>(
    arch: &mut A,
    common: &ScanCommonInputs<'_>,
    file: FileId,
    obj: &ObjectFile<'_>,
    placements: ScanTargets<'_>,
) -> Result<ScanResult> {
    let cx = FileCx::new(common, file, obj);
    let mut out = Demands::new();
    scan_sections(arch, &cx, placements, placements.indices(), &mut out)?;
    arch.finish(&cx, &mut out)?;
    Ok(if common.defer_global_got { out.finish_for_got_merge(common.resolution.globals.len()) } else { out.finish() })
}

/// Scan consecutive ranges into separate demands and combine them in section order.
/// The error, if any, is about every relocation that the target refuses.
#[inline]
pub fn scan_sections<A: RelocScan>(
    arch: &mut A,
    cx: &FileCx<'_>,
    placements: ScanTargets<'_>,
    sections: Range<usize>,
    out: &mut Demands,
) -> Result<()> {
    assert!(sections.start <= sections.end && sections.end <= placements.indices().end);
    let refused = Collector::default();
    for shndx in sections {
        let target = placements.get(shndx).unwrap();
        if target == DROPPED || target == MERGE_SEC {
            continue;
        }
        let scanned = (|| -> Result<()> {
            if target == EH_FRAME_SEC {
                return arch.eh_frame(cx, shndx, out);
            }
            // A script can put an unloaded input (`.note.stapsdt`, by `.note.*`)
            // in a loaded output. As in GNU ld and LLD, its words keep their
            // link-time values: the loader has nothing to relocate there.
            let flags = cx.common.section_flags[target.output_index()] & cx.obj.sections[shndx].sh_flags;
            let alloc = flags & SHF_ALLOC != 0;
            if !A::DEBUG && !alloc {
                return Ok(());
            }
            let relas = cx.obj.relas_for(shndx)?;
            let section = &mut arch.section(cx, shndx, relas)?;
            let (words, refused) = (out.absolute.len(), &refused);
            // Most links have no IFUNC: they get a copy of the loop without the
            // check, and the copy with it stays out of their way.
            if cx.has_ifuncs {
                let scanner = &mut Scanner::<A, true> { arch, section, shndx, refused };
                scan_rows_with_ifuncs(scanner, cx, shndx, *relas, alloc, out)?;
            } else {
                scan_rows(&mut Scanner::<A, false> { arch, section, shndx, refused }, cx, shndx, *relas, alloc, out)?;
            }
            // An empty section has no copy, whose bounds check would refuse its words.
            let copied = cx.obj.sections[shndx].sh_size != 0 || out.absolute.len() == words;
            anyhow::ensure!(copied, "{}: relocation of an address in empty section {shndx}", cx.obj.name);
            Ok(())
        })();
        if let Err(error) = scanned {
            refused.push(error);
        }
    }
    refused.finish()
}

#[inline(never)]
fn scan_rows_with_ifuncs<T: Rows>(
    target: &mut T,
    cx: &FileCx<'_>,
    shndx: usize,
    relas: Relocations<'_>,
    alloc: bool,
    out: &mut Demands,
) -> Result<()> {
    scan_rows(target, cx, shndx, relas, alloc, out)
}

/// What the loop asks about one section: [`RelocScan`] with the section's
/// state bound. Without its lifetime Aeneas can translate the loop.
trait Rows {
    type Class: Copy;
    fn classify(&self, cx: &FileCx<'_>, rela: &Rela, alloc: bool) -> Result<Option<Self::Class>>;
    fn absolute(&self, class: Self::Class, alloc: bool) -> bool;
    fn resolves(&self, cx: &FileCx<'_>, class: Self::Class) -> bool;
    fn scan(&mut self, class: Self::Class, site: &Site<'_>, out: &mut Demands) -> Result<usize>;
}
/// `IFUNCS`: the link has an IFUNC.
struct Scanner<'x, 'a, A: RelocScan, const IFUNCS: bool> {
    arch: &'x mut A,
    section: &'x mut A::Section<'a>,
    shndx: usize,
    /// A refused relocation asks for nothing, and the scan goes on to find the others.
    refused: &'x Collector,
}
impl<A: RelocScan, const IFUNCS: bool> Rows for Scanner<'_, '_, A, IFUNCS> {
    type Class = A::Class;
    #[inline(always)]
    fn classify(&self, cx: &FileCx<'_>, rela: &Rela, alloc: bool) -> Result<Option<A::Class>> {
        let class = self.arch.classify::<IFUNCS>(cx, rela, alloc);
        Ok(self.refused.accept(class, cx.obj, (self.shndx, rela.r_offset)))
    }
    #[inline(always)]
    fn absolute(&self, class: A::Class, alloc: bool) -> bool {
        (!A::DEBUG || alloc) && self.arch.absolute(class)
    }
    #[inline(always)]
    fn resolves(&self, cx: &FileCx<'_>, class: A::Class) -> bool {
        self.arch.resolves(cx, class)
    }
    #[inline(always)]
    fn scan(&mut self, class: A::Class, site: &Site<'_>, out: &mut Demands) -> Result<usize> {
        let ifunc = if IFUNCS { scan_ifunc(self.arch, class, site, out) } else { Ok(()) };
        let consumed = ifunc.and_then(|()| self.arch.scan(class, site, self.section, out));
        Ok(self.refused.accept(consumed, site.cx.obj, (site.shndx, site.rela.r_offset)))
    }
}

/// Visit each relocation in order, but not the ones that `scan` consumed.
#[inline(always)]
fn scan_rows<T: Rows>(
    target: &mut T,
    cx: &FileCx<'_>,
    shndx: usize,
    relas: Relocations<'_>,
    alloc: bool,
    out: &mut Demands,
) -> Result<()> {
    // Allocated input sections' symbol indices were checked as they were read.
    let loose = cx.obj.sections[shndx].sh_flags & SHF_ALLOC == 0;
    let mut index = 0;
    while index < relas.len() {
        index += scan_row(target, cx, (shndx, relas, index), (alloc, loose), out)?;
    }
    Ok(())
}

/// Scan one relocation. Returns how many are done, with those it consumed.
#[inline(always)]
fn scan_row<T: Rows>(
    target: &mut T,
    cx: &FileCx<'_>,
    (shndx, relas, index): (usize, Relocations<'_>, usize),
    (alloc, loose): (bool, bool),
    out: &mut Demands,
) -> Result<usize> {
    let mut decoded = std::mem::MaybeUninit::uninit();
    let rela = relas.at_with_scratch(index, &mut decoded);
    if loose && rela.sym() as usize >= cx.obj.symbols.len() {
        anyhow::bail!("{}: relocation references bad symbol index {}", cx.obj.name, rela.sym());
    }
    let Some(class) = target.classify(cx, rela, alloc)? else {
        return Ok(1);
    };
    if target.absolute(class, alloc) {
        out.absolute.push(SectionRelocationId::from_usize_unchecked(shndx, index));
    }
    if !target.resolves(cx, class) {
        return Ok(1);
    }
    let consumed = target.scan(class, &Site { cx, shndx, relas: &relas, index, rela, alloc }, out)?;
    if consumed == 0 {
        return Ok(1);
    }
    note_consumed(cx, shndx, &relas.slice(index + 1..).slice(..consumed), out);
    Ok(1 + consumed)
}

/// What a reference to an IFUNC needs, before the target's own hook.
#[inline(always)]
fn scan_ifunc<A: RelocScan>(arch: &A, class: A::Class, site: &Site<'_>, out: &mut Demands) -> Result<()> {
    use bald_elf_types::{EM_386, EM_ARM, EM_PPC64, EM_RISCV, EM_X86_64};
    let &Site { cx, shndx, rela, alloc, .. } = site;
    let (machine, abi) = (cx.obj.e_machine, cx.obj.e_flags & 3);
    if arch.collect_ifunc(class)
        && !((matches!(machine, EM_386 | EM_X86_64 | EM_ARM | EM_RISCV)
            || machine == EM_PPC64 && abi == 2 && site.flags() & bald_reloc_scan::GF_RELAXABLE == 0)
            && arch.absolute(class)
            && site.gidx().is_some_and(|id| {
                cx.global_flags[id.index()] & (bald_reloc_scan::GF_IFUNC | GF_INTERPOSABLE)
                    == (bald_reloc_scan::GF_IFUNC | GF_INTERPOSABLE)
            }))
    {
        match A::IFUNC {
            Ifunc::Collect | Ifunc::CollectAllocated => {
                if (A::IFUNC == Ifunc::Collect || alloc)
                    && let Some(t) = ifunc_target(cx.obj, cx.global_flags, site.gidx(), site.target())
                    && !(alloc && !cx.common.lld && cx.common.pic && arch.absolute(class) && direct_ifunc_word(*site))
                {
                    out.ifunc_targets.push(t);
                    if alloc
                        && (bald_reloc_ifunc_address::Reference {
                            machine,
                            abi,
                            kind: rela.rtype(),
                            lld: cx.common.lld,
                            pic: cx.common.pic,
                            absolute: arch.absolute(class),
                            writable: cx.obj.sections[shndx].sh_flags & bald_elf_types::SHF_WRITE != 0,
                        })
                        .needs_stub()
                    {
                        out.canonical_ifuncs.get_or_insert_with(Default::default).push(t);
                    }
                }
            }
            Ifunc::Refuse(arch_name) => {
                if ifunc_target(cx.obj, cx.global_flags, site.gidx(), site.target()).is_some() {
                    return Err(bald_reloc_scan::refuse_ifunc(cx.obj, site.target().sym, arch_name));
                }
            }
        }
    }
    Ok(())
}

/// GNU resolves a PIC data word directly, without an unused canonical stub.
/// Only actual IFUNC words reach this helper; ordinary scans pay no byte read.
#[cold]
fn direct_ifunc_word(site: Site<'_>) -> bool {
    let (machine, abi) = (site.cx.obj.e_machine, site.cx.obj.e_flags & 3);
    let preemptible = || site.gidx().is_some_and(|id| site.cx.common.preemptible.contains(&id));
    let zero = || {
        let offset = usize::try_from(site.rela.r_offset).unwrap_or(usize::MAX);
        offset.checked_add(4).and_then(|end| site.section_bytes().ok()?.get(offset..end)) == Some(&[0; 4])
    };
    site.rela.r_addend == 0 && bald_reloc_ifunc_address::gnu_direct_word(machine, abi, preemptible, zero)
}

/// A relocation a relaxed sequence consumed (the `__tls_get_addr` call an
/// executable's general- or local-dynamic TLS access drops) is still a
/// live section's reference: an import it names stays in `.dynsym`, as
/// LLD marks it used before relaxing and GNU ld keeps it too.
#[cold]
#[inline(never)]
pub fn note_consumed(cx: &FileCx<'_>, shndx: usize, relas: &Relocations<'_>, out: &mut Demands) {
    for rela in relas {
        let Some(global) = cx.global(rela.sym() as usize) else { continue };
        if cx.global_flags[global.index()] & bald_reloc_scan::GF_DYNAMIC != 0 {
            out.relaxed_imports.push(global);
        }
        // A deferred `__tls_get_addr` is reported only where a reference survives.
        if matches!(cx.common.resolution.globals[global.index()].def, bald_resolve_types::Definition::DeferredUndef) {
            out.consumed_deferred.get_or_insert_with(Default::default).push((shndx, rela.r_offset));
        }
    }
}
