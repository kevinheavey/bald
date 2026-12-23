//! The ppc64 call plan of each `bl` in a laid-out link: the one view both
//! the thunk planner and the relocation writer ask, so the thunks planned
//! are the thunks the calls take.
//!
//! In ELFv1 a function symbol names its descriptor in `.opd`, so a call
//! first finds the code the descriptor points at: the value of the
//! descriptor's own `R_PPC64_ADDR64`, in whichever file defines it.

use anyhow::{Result, bail};
use bald_elf_abi::Rela;
use bald_elf_ppc64::toc_switch::TocSwitch;
use bald_elf_ppc64::{
    R_PPC64_REL14, R_PPC64_REL14_BRNTAKEN, R_PPC64_REL14_BRTAKEN, R_PPC64_REL24, R_PPC64_REL24_NOTOC,
    R_PPC64_REL24_P9NOTOC, R_PPC64_TLSGD, R_PPC64_TLSLD, V1_DESCRIPTOR, iplt_notoc_shift, iplt_toc_shift,
    local_entry_offset, plt_notoc_shift, preserves_r2, uses_toc,
};
use bald_elf_ppc64_abi::R_PPC64_ADDR64;
use bald_elf_types::{STT_GNU_IFUNC, STT_SECTION};
use bald_input_types::{FileId, FileRef, GlobalId, InputSectionId, ObjectFile, SectionId, SymbolId, SymbolValue};
use bald_layout_types::{PLT_ENTRY_SIZE, PltSlotId};
use bald_ppc64_tocs::Tocs;
use bald_reloc_records::Relocations;
use bald_reloc_scan::{GF_IFUNC, GF_INTERPOSABLE};
use bald_reloc_scan_ppc64::{RelaxedCall, section_has_tls_markers};
use bald_reloc_scan_ppc64_calls::{CallPlan, CallSite, plan_call};
use bald_resolve_types::{Definition, Resolution};
use rustc_hash::FxHashMap;

/// The PLT's call stubs.
#[derive(Clone, Copy)]
pub struct PltStubs<'a> {
    /// The first call stub (entry 0's).
    first: u64,
    map: &'a FxHashMap<GlobalId, PltSlotId>,
}

/// Everything a call's plan depends on.
#[derive(Clone, Copy)]
pub struct Calls<'a, 'link> {
    resolution: &'a Resolution<'link>,
    values: &'a [&'link [SymbolValue]],
    symbol_flags: &'a [&'link [u8]],
    global_flags: &'a [u8],
    shared: bool,
    plt: Option<PltStubs<'a>>,
    /// Generated IFUNC code address and resolver count.
    iplt: Option<(u64, u64)>,
    /// The input objects, to find a callee's section, or in ELFv1 its
    /// descriptor, wherever it is defined.
    files: &'a [FileRef<'link>],
    /// ELFv1: `.igot`'s address (an IFUNC's value is its slot).
    v1: Option<u64>,
    /// In a link with several TOCs, them and the caller's.
    tocs: Option<(&'a Tocs, usize)>,
}

/// What a call reaches, for the TOC it needs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callee {
    /// A call stub, which loads its target from a slot.
    Stub,
    Section(InputSectionId),
    /// An address that is in no input section.
    Address,
}

impl<'a, 'link> Calls<'a, 'link> {
    /// The PLT and IFUNC stubs from the laid-out sections.
    pub fn new(
        resolution: &'a Resolution<'link>,
        symbols: (&'a [&'link [SymbolValue]], &'a [&'link [u8]]),
        global_flags: &'a [u8],
        shared: bool,
        ifunc: Option<(u64, u64, u64)>,
        plt: Option<(u64, &'a FxHashMap<GlobalId, PltSlotId>)>,
        v1: bool,
    ) -> Self {
        let (values, symbol_flags) = symbols;
        // Script hosts may contain unrelated bytes, and GNU scripts retain an
        // empty data `.iplt`. The generated layout owns the actual stub count.
        let iplt = ifunc.map(|(code, count, _)| (code, count));
        Calls {
            resolution,
            values,
            symbol_flags,
            global_flags,
            shared,
            plt: plt.map(|(first, map)| PltStubs { first, map }),
            iplt,
            files: &[],
            v1: v1.then(|| ifunc.map_or(0, |(_, _, slots)| slots)),
            tocs: None,
        }
    }

    /// The link's TOCs, if it has several.
    #[inline]
    pub fn with_tocs(self, tocs: Option<&'a Tocs>) -> Self {
        Calls { tocs: tocs.map(|tocs| (tocs, 0)), ..self }
    }

    /// The calls of the code in `section`.
    #[inline]
    pub fn from_section(self, section: InputSectionId) -> Self {
        Calls { tocs: self.tocs.map(|(tocs, _)| (tocs, tocs.plan.group(section))), ..self }
    }

    /// The input objects a call's callee is looked up in.
    pub fn with_files(self, files: &'a [FileRef<'link>]) -> Self {
        Calls { files, ..self }
    }

    /// ELFv1: where a call to `sym` plus `addend` branches when `sym` names
    /// a function's descriptor in `.opd` — the value of the descriptor's
    /// `R_PPC64_ADDR64`, plus the addend (a section symbol's addend picks
    /// the descriptor instead). `None` when `sym` is no descriptor: a label
    /// in code, an import, an IFUNC (whose value is its `.igot` slot).
    #[inline]
    pub fn code_address(&self, file: usize, obj: &ObjectFile, sym: SymbolId, addend: i64) -> Result<Option<u64>> {
        if self.v1.is_none() {
            return Ok(None);
        }
        self.descriptor_address(file, obj, sym, addend)
    }

    fn descriptor_address(&self, file: usize, obj: &ObjectFile, sym: SymbolId, addend: i64) -> Result<Option<u64>> {
        let Some((def_file, rela, extra)) = self.descriptor(file, obj, sym, addend)? else {
            return Ok(None);
        };
        let target = SymbolId::from_u32(rela.sym()).index();
        let code = self.values[def_file]
            .get(target)
            .and_then(|value| value.get(self.symbol_flags[def_file][target]))
            .unwrap_or(0);
        Ok(Some(code.wrapping_add(rela.r_addend as u64).wrapping_add(extra as u64)))
    }

    /// The input symbol that defines `sym`: its file, and its index there.
    fn definition(&self, file: usize, obj: &ObjectFile, sym: SymbolId) -> Option<(usize, usize)> {
        match self.global(file, obj, sym) {
            Some(mut global) => {
                // A GNU script's `alias = sf` names the same descriptor.
                // Chase only recorded aliases, never unrelated equal addresses.
                for _ in 0..self.resolution.script_symbols.len() {
                    let Some(target) = self.resolution.script_symbol(global).and_then(|s| s.alias) else {
                        break;
                    };
                    global = target;
                }
                let origin = self.resolution.globals[global.index()].def.section()?;
                Some((origin.file.index(), origin.sym.index()))
            }
            None => Some((file, sym.index())),
        }
    }

    /// The code address a function descriptor holds: the descriptor's file,
    /// its relocation there, and what the call adds to it.
    fn descriptor(
        &self,
        file: usize,
        obj: &ObjectFile,
        sym: SymbolId,
        addend: i64,
    ) -> Result<Option<(usize, Rela, i64)>> {
        if self.v1.is_none() {
            return Ok(None);
        }
        let Some((def_file, def_sym)) = self.definition(file, obj, sym) else {
            return Ok(None);
        };
        let def_obj: &ObjectFile = if sym.index() < obj.first_global {
            obj
        } else if let Some(def) = self.files.get(def_file) {
            def
        } else {
            return Ok(None);
        };
        let symbol = &def_obj.symbols[def_sym];
        if symbol.sym_type() == STT_GNU_IFUNC {
            return Ok(None);
        }
        let Some(shndx) = def_obj.sym_real_section(def_sym).map(|s| s.index()) else {
            return Ok(None);
        };
        if def_obj.section_name(&def_obj.sections[shndx]) != b".opd" {
            return Ok(None);
        }
        let (at, extra) = match symbol.sym_type() {
            STT_SECTION => (symbol.st_value.wrapping_add(addend as u64), 0),
            _ => (symbol.st_value, addend),
        };
        let relas = def_obj.relas_for(shndx)?;
        // Split `.opd` sections are sorted; a whole one may not be.
        let first = relas.partition_point(|r| r.r_offset < at);
        let Some(rela) = relas
            .slice(first..)
            .iter()
            .take_while(|r| r.r_offset == at)
            .chain(relas)
            .find(|r| r.r_offset == at && r.rtype() == R_PPC64_ADDR64)
        else {
            bail!(
                "{}: a call names `{}`, which is no function descriptor in {}'s .opd",
                obj.name,
                String::from_utf8_lossy(obj.sym_name(&obj.symbols[sym.index()])),
                def_obj.name
            );
        };
        Ok(Some((def_file, rela, extra)))
    }

    /// What a call to `sym` plus `addend` reaches.
    pub fn callee(&self, file: usize, obj: &ObjectFile, sym: SymbolId, addend: i64) -> Result<Callee> {
        let flags = self.flags(file, obj, sym);
        let symbol = &obj.symbols[sym.index()];
        let global = self.global(file, obj, sym);
        if flags & GF_IFUNC != 0
            || global.is_none() && symbol.sym_type() == STT_GNU_IFUNC
            || flags & GF_INTERPOSABLE != 0
                && self.plt.is_some_and(|plt| global.is_some_and(|global| plt.map.contains_key(&global)))
            || self.values[file][sym.index()]
                .get(self.symbol_flags[file][sym.index()])
                .is_some_and(|value| self.address_stub(value))
        {
            return Ok(Callee::Stub);
        }
        let (def_file, def_sym) = match self.descriptor(file, obj, sym, addend)? {
            Some((file, rela, _)) => (file, rela.sym() as usize),
            None => match self.definition(file, obj, sym) {
                Some(definition) => definition,
                None => return Ok(Callee::Address),
            },
        };
        // A descriptor's own relocation can name a global another file kept.
        let def_obj = self.files[def_file];
        let (def_file, def_sym) = match self.definition(def_file, def_obj, SymbolId::from_usize_unchecked(def_sym)) {
            Some(definition) => definition,
            None => return Ok(Callee::Address),
        };
        Ok(match self.files[def_file].sym_real_section(def_sym) {
            Some(section) => Callee::Section(InputSectionId::new(
                FileId::from_usize_unchecked(def_file),
                SectionId::from_usize_unchecked(section.index()),
            )),
            None => Callee::Address,
        })
    }

    /// In a link with several TOCs, the thunk this call needs to change r2 or
    /// to find its target from r2. `slot` is what a call stub loads from.
    #[cold]
    #[inline(never)]
    fn switch(
        &self,
        (tocs, from): (&Tocs, usize),
        (file, obj, sym, addend): (usize, &ObjectFile, SymbolId, i64),
        st_other: u8,
        slot: Option<u64>,
        plan: CallPlan,
    ) -> CallPlan {
        let forced = |call: TocSwitch| CallPlan { restore_r2: true, forced: Some(call.key()), ..plan };
        if let Some(address) = slot {
            // The stubs in `.plt` and `.iplt` count on the first TOC's r2.
            return match from {
                0 => plan,
                _ => forced(TocSwitch { from, to: from, address, load: true }),
            };
        }
        // `code_address` has reported an ELFv1 callee without a descriptor.
        if let Ok(Callee::Section(section)) = self.callee(file, obj, sym, addend) {
            let to = tocs.plan.group(section);
            if to != from && (uses_toc(st_other) || tocs.plan.users.contains(&section)) {
                return forced(TocSwitch { from, to, address: plan.target, load: false });
            }
        }
        // One that only saves r2 for a callee that may clobber it.
        match plan.forced {
            Some(_) if from != 0 => forced(TocSwitch { from, to: from, address: plan.target, load: false }),
            _ => plan,
        }
    }

    fn global(&self, file: usize, obj: &ObjectFile, sym: SymbolId) -> Option<GlobalId> {
        (sym.index() >= obj.first_global).then(|| self.resolution.file_globals[file][sym.index() - obj.first_global])
    }

    /// The flag byte of the global `sym` names, zero for a local.
    fn flags(&self, file: usize, obj: &ObjectFile, sym: SymbolId) -> u8 {
        self.global(file, obj, sym).map_or(0, |g| self.global_flags[g.index()])
    }

    // Canonicalization clears GF_IFUNC for pointer relocations. Calls still
    // need the TOC/notoc twin of the proven address stub, or the ELFv1 stub
    // for its descriptor slot, never the resolver's original local entry.
    fn address_stub(&self, value: u64) -> bool {
        self.iplt.is_some_and(|(base, count)| match self.v1 {
            Some(igot) => {
                let offset = value.wrapping_sub(igot);
                offset.is_multiple_of(V1_DESCRIPTOR) && offset / V1_DESCRIPTOR < count
            }
            None => {
                let offset = value.wrapping_sub(base);
                offset.is_multiple_of(16) && offset / 16 < count
            }
        })
    }

    /// Plan the call `rela` makes to `sym`, whose value plus addend is
    /// `value`. `None` means the callee's local-entry field is reserved.
    pub fn plan(&self, file: usize, obj: &ObjectFile, rela: &Rela, sym: SymbolId, value: u64) -> Option<CallPlan> {
        let notoc = matches!(rela.rtype(), R_PPC64_REL24_NOTOC | R_PPC64_REL24_P9NOTOC);
        let flags = self.flags(file, obj, sym);
        let symbol = &obj.symbols[sym.index()];
        let plt = (flags & (GF_INTERPOSABLE | GF_IFUNC) != 0)
            .then(|| {
                let plt = self.plt?;
                let slot = plt.map.get(&self.global(file, obj, sym)?)?;
                let stub = plt.first + slot.byte_offset(PLT_ENTRY_SIZE);
                let stub = stub.wrapping_add_signed(rela.r_addend);
                let slot = self.tocs.map(|(tocs, _)| tocs.plt.0 + tocs.plt.1 * u64::from(slot.get()));
                Some(((stub, stub.wrapping_add(plt_notoc_shift(plt.map.len() as u64))), slot))
            })
            .flatten();
        let ifunc =
            (if sym.index() >= obj.first_global { flags & GF_IFUNC != 0 } else { symbol.sym_type() == STT_GNU_IFUNC })
                || self.address_stub(value.wrapping_sub(rela.r_addend as u64));
        // An IFUNC's value is its `.iplt` address stub — or in ELFv1 its
        // `.igot` descriptor slot, whose call stub is at the same index.
        let stubs = plt.or_else(|| {
            let (iplt, count) = self.iplt.filter(|_| ifunc)?;
            if let Some(igot) = self.v1 {
                let index = value.wrapping_sub(igot) / V1_DESCRIPTOR;
                let stub = iplt.wrapping_add(index.wrapping_mul(16));
                return Some(((stub, stub), Some(igot + index * V1_DESCRIPTOR)));
            }
            let index = value.wrapping_sub(iplt) / 16;
            let slot = self.tocs.map(|(tocs, _)| tocs.iplt.0 + tocs.iplt.1.wrapping_mul(index));
            Some(((value.wrapping_add(iplt_toc_shift(count)), value.wrapping_add(iplt_notoc_shift(count))), slot))
        });
        let st_other = match (symbol.sym_type(), sym.index() >= obj.first_global) {
            (STT_SECTION, _) => 0,
            (_, true)
                if self
                    .global(file, obj, sym)
                    .is_some_and(|g| matches!(self.resolution.globals[g.index()].def, Definition::WeakUndef)) =>
            {
                0
            }
            (_, true) => flags,
            (_, false) => symbol.st_other,
        };
        let plan = plan_call(CallSite { notoc, value, st_other, stubs: stubs.map(|(stubs, _)| stubs) })?;
        Some(match self.tocs {
            Some(tocs) if !notoc => {
                self.switch(tocs, (file, obj, sym, rela.r_addend), st_other, stubs.and_then(|(_, slot)| slot), plan)
            }
            _ => plan,
        })
    }

    /// The thunk key of a planned call, should its target be out of reach.
    /// The long branches of `Calls::new`'s one TOC start from its r2, so
    /// code with another takes the PC-relative kind.
    pub fn thunk_key(&self, plan: CallPlan, notoc: bool) -> u64 {
        plan.thunk_key(notoc || self.tocs.is_some_and(|(_, toc)| toc != 0))
    }

    /// A conditional branch also enters a function at its local entry (or
    /// at the code named by an ELFv1 descriptor). PLT calls use their stub
    /// and restore r2 after the branch; forced TOC interworking needs a thunk.
    #[inline(always)]
    pub fn local_branch(&self, file: usize, obj: &ObjectFile, rela: &Rela, sym: SymbolId, value: u64) -> Result<u64> {
        let value = self.code_address(file, obj, sym, rela.r_addend)?.unwrap_or(value);
        if value & 3 != 0 {
            anyhow::bail!("{}: ppc64 branch target {value:#x} is not 4-byte aligned", obj.name);
        }
        let symbol = &obj.symbols[sym.index()];
        let flags = self.flags(file, obj, sym);
        let global = sym.index() >= obj.first_global;
        let ifunc = (if global { flags & GF_IFUNC != 0 } else { symbol.sym_type() == STT_GNU_IFUNC })
            || self.address_stub(value.wrapping_sub(rela.r_addend as u64));
        if flags & GF_INTERPOSABLE == 0 && !ifunc {
            let other = if symbol.sym_type() == STT_SECTION
                || global
                    && self
                        .global(file, obj, sym)
                        .is_some_and(|g| matches!(self.resolution.globals[g.index()].def, Definition::WeakUndef))
            {
                0
            } else if global {
                flags
            } else {
                symbol.st_other
            };
            let local = local_entry_offset(other)
                .ok_or_else(|| bald_error::unsupported("ppc64 conditional branch has a reserved local entry"))?;
            if preserves_r2(other) && self.tocs.is_none() {
                return Ok(value.wrapping_add(local));
            }
        }
        self.conditional_interworking(file, obj, rela, sym, value)
    }

    fn conditional_interworking(
        &self,
        file: usize,
        obj: &ObjectFile,
        rela: &Rela,
        sym: SymbolId,
        value: u64,
    ) -> Result<u64> {
        let plan = self
            .plan(file, obj, rela, sym, value)
            .ok_or_else(|| bald_error::unsupported("ppc64 conditional branch has a reserved local entry"))?;
        if plan.forced.is_some() {
            bail!("{}: ppc64 conditional branch requires a TOC interworking stub", obj.name);
        }
        Ok(plan.target)
    }

    /// Each call of one section that branches somewhere, as (offset, thunk
    /// key): what the thunk planner measures. Calls a TLS rewrite removes
    /// and calls to an undefined weak function (which branch to themselves)
    /// are left out.
    pub fn section_calls(
        &self,
        file: usize,
        obj: &ObjectFile,
        relas: &Relocations<'_>,
        mut push: impl FnMut(u64, u64, bool, bool),
    ) -> Result<()> {
        let values = self.values[file];
        let mut markers = None;
        let mut relaxed_call = RelaxedCall::default();
        for rela in relas {
            let rtype = rela.rtype();
            let sym = SymbolId::from_u32(rela.sym());
            if sym.index() >= obj.symbols.len() {
                continue;
            }
            let markers = || *markers.get_or_insert_with(|| section_has_tls_markers(obj, relas));
            match rtype {
                R_PPC64_TLSGD | R_PPC64_TLSLD => {
                    let interposable = self.flags(file, obj, sym) & GF_INTERPOSABLE != 0;
                    relaxed_call.marker(rtype, rela.r_offset, self.shared, interposable, markers);
                }
                R_PPC64_REL14 | R_PPC64_REL14_BRTAKEN | R_PPC64_REL14_BRNTAKEN => {
                    let Some(value) = values[sym.index()].get(self.symbol_flags[file][sym.index()]) else {
                        continue;
                    };
                    let target = self.local_branch(file, obj, &rela, sym, value.wrapping_add_signed(rela.r_addend))?;
                    if target & 3 != 0 {
                        bail!("{}: ppc64 branch target {target:#x} is not 4-byte aligned", obj.name);
                    }
                    if target == 0 && obj.symbols[sym.index()].is_undef() {
                        continue;
                    }
                    push(rela.r_offset, target, false, true);
                }
                R_PPC64_REL24 | R_PPC64_REL24_NOTOC | R_PPC64_REL24_P9NOTOC if !relaxed_call.take(rela.r_offset) => {
                    let Some(value) = values[sym.index()].get(self.symbol_flags[file][sym.index()]) else {
                        continue;
                    };
                    let value = self
                        .code_address(file, obj, sym, rela.r_addend)?
                        .unwrap_or(value.wrapping_add_signed(rela.r_addend));
                    let Some(plan) = self.plan(file, obj, &rela, sym, value) else {
                        continue;
                    };
                    if plan.target & 3 != 0 {
                        anyhow::bail!("{}: ppc64 branch target {:#x} is not 4-byte aligned", obj.name, plan.target);
                    }
                    if plan.target == 0 && obj.symbols[sym.index()].is_undef() {
                        continue;
                    }
                    push(
                        rela.r_offset,
                        self.thunk_key(plan, matches!(rtype, R_PPC64_REL24_NOTOC | R_PPC64_REL24_P9NOTOC)),
                        plan.forced.is_some(),
                        false,
                    );
                }
                _ => {}
            }
        }
        Ok(())
    }
}

/// GNU auto enables new stubs only when an input uses prefixed PC-relative code.
pub fn power10_stubs(mode: Option<bool>, lld: bool, files: &[FileRef<'_>]) -> bool {
    mode.unwrap_or_else(|| {
        lld || files.iter().any(|file| {
            (0..file.sections.len()).any(|i| {
                file.relas_for(i)
                    .is_ok_and(|relas| relas.iter().any(|rela| matches!(rela.rtype(), 132..=135 | 146..=150)))
            })
        })
    })
}
