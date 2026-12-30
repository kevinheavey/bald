pub mod arm;

use anyhow::{Context, Result, anyhow, bail};
use bald_macho_name_map::NameMap;

use bald_macho_core::{Arch, Def, Imports, MachoPlacements, OutSec, Placement, is_tlvp_reloc};
use bald_macho_folds::Folds;
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_known_addresses::KnownAddresses;
use bald_macho_loh::{relocation_field, relocation_field32};
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_read::pairs::paired_relocations;
use bald_macho_reloc_field::section::{self, Link, Place, Sites};
use bald_macho_reloc_field::{Failure, Names, difference::Ends};
use bald_macho_reloc_target::liveness::{behind, difference_string, other_string, string_symbol, within_own_string};
use bald_macho_reloc_target::{
    RelocTargetContext, check_literal_target, definition, difference_ends, got_extern, reloc_target, section_in_addr,
    section_out_addr,
};
use bald_macho_symbol_errors::places::Overflows;
use bald_macho_types::{
    ARM64_RELOC_BRANCH26, ARM64_RELOC_POINTER_TO_GOT, ARM64_RELOC_SUBTRACTOR, CPU_TYPE_ARM64, RelocationInfo,
    X86_64_RELOC_BRANCH, X86_64_RELOC_SUBTRACTOR, X86_64_RELOC_TLV, X86_64_RELOC_UNSIGNED,
};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// Link-wide tables shared by every per-section relocation job.
#[derive(Clone, Copy)]
pub struct RelocContext<'a> {
    pub out_secs: &'a [OutSec],
    pub placements: &'a MachoPlacements,
    pub objects: &'a [MachoObject<'a>],
    pub object_names: &'a ObjectNames,
    pub globals: &'a NameMap<Def>,
    pub imports: &'a Imports,
    pub demangle: bool,
    pub overflows: &'a Overflows,
    pub sections: &'a bald_macho_reloc_target::SectionIndex<'a>,
    pub thunks: &'a bald_macho_thunks::BranchThunks,
    pub islands: bald_macho_thunks::Islands<'a>,
    /// Not for 32-bit ARM.
    pub known: Option<&'a KnownAddresses>,
    /// Set if a relocation that is not for a thread-local variable may
    /// reach one: nothing says that its target is anything else.
    pub thread_local: &'a AtomicBool,
}

impl<'a> RelocContext<'a> {
    /// Shared by the once-per-slot preflight and slotless TLV operands.
    pub fn is_tlv_definition(&self, definition: Def) -> bool {
        let kind = match definition {
            Def::Section { obj, sect, .. } => Some(self.objects[obj.index()].sections[sect.index()].sect_type()),
            Def::Absolute { .. } => Some(0),
            Def::Common { addr } => self
                .out_secs
                .iter()
                .find(|section| addr >= section.addr && addr - section.addr < section.extent.allocated())
                .map(|section| section.flags & bald_macho_types::SECTION_TYPE),
        };
        // The Mach header is in no section.
        kind == Some(bald_macho_types::S_THREAD_LOCAL_VARIABLES)
    }

    /// A TLV operand addresses a descriptor, not ordinary data. Undefined
    /// imports have no local section to inspect; resolved local definitions
    /// must already have the descriptor section type.
    pub fn validate_tlv(&self, oi: ObjectId, symbol: SymbolId) -> Result<()> {
        let object = &self.objects[oi.index()];
        let def = definition(object, oi, symbol, self.object_names, self.globals);
        // An imported TLVP operand must have its descriptor slot. A body
        // patch can introduce this relocation to a pre-existing ordinary import;
        // decline that patch so the full link validates the dylib's symbol kind.
        if def.is_none() && self.imports.names.contains(&self.symbol_name(oi, symbol)) {
            bail!("{}: TLV relocation requires a thread-local import slot", object.name);
        }
        if let Some(def) = def
            && !self.is_tlv_definition(def)
        {
            bail!(
                "{}: TLV relocation requires that symbol {} be thread-local",
                object.name,
                String::from_utf8_lossy(object.sym_name(&object.symbols[symbol.index()]))
            );
        }
        Ok(())
    }

    #[inline]
    fn target_context(&self) -> RelocTargetContext<'a> {
        RelocTargetContext {
            out_secs: self.out_secs,
            placements: self.placements,
            objects: self.objects,
            object_names: self.object_names,
            globals: self.globals,
            demangle: self.demangle,
        }
    }

    #[inline]
    fn known_target(&self, oi: ObjectId, r: RelocationInfo) -> Option<u64> {
        self.known?.target(self.objects, self.object_names, oi, r)
    }

    #[inline]
    fn symbol_name(&self, oi: ObjectId, symbol: SymbolId) -> NameId {
        self.object_names.get(InputSymbolId::new(oi, symbol))
    }

    /// The local GOT (`tlv: false`) or `__thread_ptrs` slot for `symbol`:
    /// a non-external symbol's own, else the one for its name.
    #[inline]
    fn slot<const TLV: bool>(&self, oi: ObjectId, symbol: SymbolId) -> Option<u64> {
        let sym = &self.objects[oi.index()].symbols[symbol.index()];
        let imports = self.imports;
        if (sym.is_defined_sect() || sym.is_absolute()) && !sym.is_ext() {
            let id = InputSymbolId::new(oi, symbol);
            if TLV {
                return imports.tlv_symbol.get(&id).copied();
            }
            return imports.local_got_symbol.get(&id).copied();
        }
        let name = self.symbol_name(oi, symbol);
        if TLV { imports.tlv.get(&name).copied() } else { imports.local_got.get(&name).copied() }
    }

    /// The name of a global symbol. A local symbol may share its text with
    /// another object's global, but never binds to that global's stubs.
    #[inline]
    fn global_name(&self, oi: ObjectId, symbol: SymbolId) -> Option<NameId> {
        if self.objects[oi.index()].symbols[symbol.index()].is_ext() {
            Some(self.symbol_name(oi, symbol))
        } else {
            None
        }
    }

    /// The name an external symbol binds to when it is undefined here and
    /// one of the image's dylib imports.
    #[inline]
    fn import_name(&self, oi: ObjectId, symbol: SymbolId) -> Option<NameId> {
        let sym = &self.objects[oi.index()].symbols[symbol.index()];
        if sym.is_defined_sect() || sym.is_absolute() {
            return None;
        }
        let name = self.symbol_name(oi, symbol);
        if self.imports.names.contains(&name) { Some(name) } else { None }
    }

    /// The address of a symbol plus an offset that leads to another C string
    /// (`other_string`). Any other offset is from the symbol's own address,
    /// even one that leaves the symbol's atom or its input section.
    #[inline]
    fn symbol_plus(&self, oi: ObjectId, symbol: Option<SymbolId>, addend: i64) -> Option<u64> {
        if addend == 0 {
            return None;
        }
        let object = &self.objects[oi.index()];
        let (own, from) = string_symbol(object, symbol?)?;
        let value = from.wrapping_add_signed(addend);
        self.piece_addr(oi, other_string(object, own, from, value)?, value)
    }

    /// The same for the end `to` of a difference (`difference_string`), whose
    /// field is in `section`.
    #[inline]
    fn symbol_minus(
        &self,
        oi: ObjectId,
        section: InputSectionId,
        from: RelocationInfo,
        to: RelocationInfo,
        addend: i64,
    ) -> Option<i128> {
        let object = &self.objects[oi.index()];
        let (own, value) = string_symbol(object, SymbolId::from_raw(to.symbolnum()))?;
        if within_own_string(object, &object.sections[own.index()], value, value.wrapping_add_signed(addend)) {
            return None;
        }
        let source = &object.sections[section.index()];
        let mut distance = behind(object, source, from);
        let place = source.addr.wrapping_add(from.r_address as u64);
        if distance != 0 && !self.sections.same_atom(oi, place - distance, place) {
            distance = 0;
        }
        let (string, input, less) = difference_string(object, own, value, addend, distance)?;
        if string == own {
            return None;
        }
        Some(i128::from(self.piece_addr(oi, string, input)?) - i128::from(less))
    }

    /// Where an address of a string piece went.
    #[inline]
    fn piece_addr(&self, oi: ObjectId, piece: InputSectionId, input: u64) -> Option<u64> {
        let start = section_out_addr(self.out_secs, self.placements, oi, piece)?;
        Some(start + (input - self.objects[oi.index()].sections[piece.index()].addr))
    }
}

/// What the section's last relocation to a symbol found: an address is
/// mostly made by two instructions in a row, each with a relocation.
#[derive(Clone, Copy)]
struct Last {
    symbol: Option<SymbolId>,
    found: Found,
}

#[derive(Clone, Copy)]
enum Found {
    /// The name dyld looks up.
    Import(NameId),
    /// The address, if it came from the tables, so is no thread-local
    /// variable's.
    Address(u64),
    Nothing,
}

impl Last {
    const NONE: Self = Self { symbol: None, found: Found::Nothing };
}

/// A relocation, and the tables that say what it names.
struct Site<'a, 'c> {
    context: &'c RelocContext<'a>,
    object: ObjectId,
    reloc: RelocationInfo,
    /// What it found itself.
    own: Last,
}

impl<'a, 'c> Site<'a, 'c> {
    #[inline]
    fn new(context: &'c RelocContext<'a>, object: ObjectId, reloc: RelocationInfo, last: &mut Last) -> Self {
        let symbol = reloc.is_extern().then(|| SymbolId::from_raw(reloc.symbolnum()));
        if symbol.is_none() || last.symbol != symbol {
            let found = match symbol.and_then(|symbol| context.import_name(object, symbol)) {
                Some(name) => Found::Import(name),
                // A section's address is this relocation's alone.
                None => context.known_target(object, reloc).map_or(Found::Nothing, Found::Address),
            };
            *last = Last { symbol, found };
        }
        Self { context, object, reloc, own: *last }
    }

    /// The name that dyld looks up, which there has to be.
    fn import(&self) -> NameId {
        let Found::Import(name) = self.own.found else { unreachable!("an imported name") };
        name
    }

    /// Note a relocation with no known address that may reach a thread-local
    /// variable without being for one.
    #[inline]
    fn look_for_thread_local(&self, arch: Arch) {
        let may_reach = match self.own.found {
            Found::Address(_) => false,
            Found::Import(name) => self.context.imports.tlv.contains_key(&name),
            Found::Nothing => true,
        };
        if may_reach && !is_tlvp_reloc(arch, self.reloc.r_type()) {
            self.context.thread_local.store(true, Relaxed);
        }
    }
}

impl Names for Site<'_, '_> {
    type Error = anyhow::Error;
    #[inline]
    fn imported(&self) -> bool {
        matches!(self.own.found, Found::Import(_))
    }
    fn import_stub(&self) -> u64 {
        self.context.imports.stub[&self.import()]
    }
    fn import_slot(&self) -> u64 {
        self.context.imports.got[&self.import()]
    }
    #[inline]
    fn weak_stub(&self) -> Option<u64> {
        let stubs = &self.context.imports.weak_stub;
        if stubs.is_empty() {
            return None;
        }
        stubs.get(&self.context.global_name(self.object, self.own.symbol?)?).copied()
    }
    #[inline]
    fn selector_stub(&self) -> Option<u64> {
        let stubs = &self.context.imports.objc_stub;
        if stubs.is_empty() {
            return None;
        }
        stubs.get(&self.context.global_name(self.object, self.own.symbol?)?).copied()
    }
    #[inline]
    fn slot(&self) -> Option<u64> {
        self.context.slot::<false>(self.object, self.own.symbol?)
    }
    #[inline]
    fn thread_slot(&self) -> Option<u64> {
        self.context.slot::<true>(self.object, self.own.symbol?)
    }
    fn thread_local(&self) -> Result<()> {
        self.own.symbol.map_or(Ok(()), |symbol| self.context.validate_tlv(self.object, symbol))
    }
    #[inline]
    fn address(&self) -> Result<u64> {
        match self.own.found {
            Found::Address(address) => Ok(address),
            Found::Import(_) | Found::Nothing => reloc_target(&self.context.target_context(), self.object, self.reloc),
        }
    }
    #[inline]
    fn apart(&self, addend: i64) -> Option<u64> {
        self.context.symbol_plus(self.object, self.own.symbol, addend)
    }
    #[inline]
    fn section(&self) -> Option<u64> {
        (!self.reloc.is_extern()).then(|| section_in_addr(self.context.objects, self.object, self.reloc))
    }
    #[inline]
    fn reachable(&self, input: i128) -> Result<()> {
        check_literal_target(self.context.objects, self.object, self.reloc, input)
    }
}

/// `difference_ends`, if both ends are known.
#[inline(always)]
fn known_ends(
    context: &RelocContext<'_>,
    oi: ObjectId,
    sec: &MachoSection,
    from: RelocationInfo,
    to: RelocationInfo,
) -> Option<Ends> {
    let start = context.known_target(oi, from)?;
    let to = if sec.is_section(bald_macho_types::SectionKind::EhFrame) {
        context.known?.own_target(context.objects, context.object_names, oi, to)?
    } else {
        context.known_target(oi, to)?
    };
    Some(Ends { to, from: start, from_input: section_in_addr(context.objects, oi, from) })
}

/// A section, and the link that its relocations are for.
#[derive(Clone, Copy)]
struct SectionLink<'a, 'c, const ARM64: bool> {
    context: &'c RelocContext<'a>,
    object: ObjectId,
    section: InputSectionId,
}

impl<const ARM64: bool> SectionLink<'_, '_, ARM64> {
    const ARCH: Arch = if ARM64 { Arch::Arm64 } else { Arch::X86_64 };
}

impl<'a, 'c, const ARM64: bool> Link<Site<'a, 'c>, anyhow::Error> for SectionLink<'a, 'c, ARM64> {
    #[inline(always)]
    fn check(self, reloc: RelocationInfo) -> Result<()> {
        let object = &self.context.objects[self.object.index()];
        got_extern(Self::ARCH, object, &object.sections[self.section.index()], reloc)
    }

    #[inline(always)]
    fn ends(self, from: RelocationInfo, to: RelocationInfo) -> Result<Ends> {
        let (context, oi) = (self.context, self.object);
        let sec = &context.objects[oi.index()].sections[self.section.index()];
        if let Some(ends) = known_ends(context, oi, sec, from, to) {
            return Ok(ends);
        }
        context.thread_local.store(true, Relaxed);
        difference_ends(&context.target_context(), oi, sec, from, to)
    }

    #[inline(always)]
    fn apart(self, from: RelocationInfo, to: RelocationInfo, addend: i64) -> Option<i128> {
        self.context.symbol_minus(self.object, self.section, from, to, addend)
    }

    #[inline(always)]
    fn second(self, to: RelocationInfo) -> Site<'a, 'c> {
        Site::new(self.context, self.object, to, &mut { Last::NONE })
    }

    #[cold]
    fn unpaired(self) -> anyhow::Error {
        anyhow!("SUBTRACTOR without its paired relocation")
    }

    #[cold]
    #[inline(never)]
    fn refuse(
        self,
        out: &mut [u8],
        reloc: RelocationInfo,
        place: Option<u64>,
        failure: Failure<anyhow::Error>,
    ) -> Result<()> {
        let object = &self.context.objects[self.object.index()];
        if place.is_some() && dtrace::<ARM64>(out, reloc.r_address as usize, object, reloc)? {
            return Ok(());
        }
        refusal(failure, self.context, (self.object, self.section), reloc, place.unwrap_or(0), out.len())
    }
}

/// What the relocations of a section change besides its bytes.
struct SectionSites<'a, 'c, const ARM64: bool> {
    link: SectionLink<'a, 'c, ARM64>,
    last: Last,
    /// Whether a branch here may need a thunk.
    routes: bool,
}

impl<'a, 'c, const ARM64: bool> Sites<Site<'a, 'c>, anyhow::Error> for SectionSites<'a, 'c, ARM64> {
    #[inline(always)]
    fn site(&mut self, reloc: RelocationInfo) -> Site<'a, 'c> {
        let names = Site::new(self.link.context, self.link.object, reloc, &mut self.last);
        names.look_for_thread_local(SectionLink::<ARM64>::ARCH);
        names
    }

    #[inline(always)]
    fn route(&mut self, index: usize, place: u64, target: u64) -> Result<u64> {
        if !self.routes {
            return Ok(target);
        }
        // Few sections need thunks.
        std::hint::cold_path();
        let SectionLink { context, object, section } = self.link;
        let branch = (AtomId::new(object, section), index);
        bald_macho_thunks::route(context.islands, context.out_secs, context.thunks, branch, place, target)
    }
}

/// Say why the relocation `r` of a `len`-byte section was refused. Its field
/// is at `place` in the output. One that does not reach its target is left
/// in `context`, for the others to be found.
#[cold]
#[inline(never)]
fn refusal(
    failure: Failure<anyhow::Error>,
    context: &RelocContext<'_>,
    section: (ObjectId, InputSectionId),
    r: RelocationInfo,
    place: u64,
    len: usize,
) -> Result<()> {
    let object = &context.objects[section.0.index()];
    let (name, kind) = (&object.name, r.r_type());
    let arm64 = object.cputype == CPU_TYPE_ARM64;
    let overflow = |what: std::borrow::Cow<'static, str>| {
        context.overflows.add(section, r, what);
        Ok(())
    };
    Err(match failure {
        Failure::Name(error) => error,
        Failure::Outside(width) => anyhow!(
            "{name}: relocation field at {:#x} (+{width} bytes) is outside the {len:#x}-byte output",
            r.r_address
        ),
        Failure::Width(width) => anyhow!(
            "{name}: relocation type {kind} at {:#x} has a {width}-byte field; it must be 4 or 8 bytes",
            r.r_address
        ),
        Failure::Overflow(_) if kind == if arm64 { ARM64_RELOC_SUBTRACTOR } else { X86_64_RELOC_SUBTRACTOR } => {
            return overflow("SUBTRACTOR difference".into());
        }
        // Both architectures give UNSIGNED the same number.
        Failure::Overflow(value) if kind == X86_64_RELOC_UNSIGNED => {
            return overflow(format!("relocation UNSIGNED to {value:#x} is").into());
        }
        Failure::Overflow(_) if !arm64 => return overflow("x86-64 pc-relative relocation".into()),
        Failure::Overflow(_) | Failure::Misaligned(_) if kind == ARM64_RELOC_BRANCH26 => {
            return overflow("BRANCH26".into());
        }
        Failure::Overflow(_) if kind == ARM64_RELOC_POINTER_TO_GOT => return overflow("POINTER_TO_GOT".into()),
        Failure::Overflow(_) => return overflow("ADRP target".into()),
        Failure::Misaligned(unit) => {
            anyhow!("{name}: {}-bit LDR/STR at {place:#x} is not {unit}-byte aligned", 8 * u64::from(unit))
        }
        Failure::NotLoad if arm64 => anyhow!("{name}: GOT or TLV load at {place:#x} is not a 64-bit LDR"),
        Failure::NotLoad if kind == X86_64_RELOC_TLV => anyhow!("{name}: TLV reloc requires MOVQ instruction"),
        Failure::NotLoad => anyhow!("{name}: GOT_LOAD reference is not a movq operand"),
        Failure::NoSlot => anyhow!("{name}: relocation at {place:#x} needs a GOT slot, but its symbol has none"),
        Failure::Unsupported => {
            let machine = if arm64 { "arm64" } else { "x86-64" };
            bald_error::unsupported(format!("{name}: unsupported {machine} reloc type {kind}"))
        }
    })
}

/// Where a section goes if filling it in is a job of its own: it has
/// relocations and bytes in the file. A folded atom shares those of its
/// representative, so it must not schedule a second writer.
#[inline]
pub fn job(
    out_secs: &[OutSec],
    placements: &MachoPlacements,
    folds: &Folds,
    atom: AtomId,
    section: &MachoSection,
) -> Option<Placement> {
    let placement = placements.get(atom)?;
    if out_secs[placement.out_sec.index()].zerofill || section.relocs.is_empty() || folds.contains_key(&atom) {
        return None;
    }
    Some(placement)
}

/// Relocate section `si`, whose output bytes are `out`, and write the branch
/// thunks that it owns.
pub fn apply_relocs_arm64(
    out: &mut [u8],
    context: &RelocContext<'_>,
    oi: ObjectId,
    si: InputSectionId,
    pl: Placement,
) -> Result<()> {
    let routes = context.thunks.routes(AtomId::new(oi, si));
    apply_relocs::<true>(out, routes, context, oi, si, pl)
}

/// Relocate section `si`, whose output bytes are `out`.
pub fn apply_relocs_x86_64(
    out: &mut [u8],
    context: &RelocContext<'_>,
    oi: ObjectId,
    si: InputSectionId,
    pl: Placement,
) -> Result<()> {
    apply_relocs::<false>(out, false, context, oi, si, pl)
}

#[inline(always)]
fn apply_relocs<const ARM64: bool>(
    out: &mut [u8],
    routes: bool,
    context: &RelocContext<'_>,
    object: ObjectId,
    section: InputSectionId,
    pl: Placement,
) -> Result<()> {
    let obj = &context.objects[object.index()];
    let sec = &obj.sections[section.index()];
    let place = Place { output: context.out_secs[pl.out_sec.index()].addr + pl.offset, input: sec.addr };
    let link = SectionLink::<ARM64> { context, object, section };
    let mut sites = SectionSites { link, last: Last::NONE, routes };
    section::apply::<ARM64, _, _, _, _>(out, link, &mut sites, paired_relocations(&sec.relocs, obj.cputype), place)
}

/// Write what a DTrace probe site holds in place of its call. It calls an
/// undefined `___dtrace_` symbol, which is neither imported nor defined, so
/// only a relocation that failed can be one. Says whether this one was.
#[cold]
#[inline(never)]
fn dtrace<const ARM: bool>(out: &mut [u8], field: usize, object: &MachoObject<'_>, r: RelocationInfo) -> Result<bool> {
    if !r.is_extern() {
        return Ok(false);
    }
    let symbol = &object.symbols[r.symbolnum() as usize];
    let name = object.sym_name(symbol);
    if symbol.is_defined_sect() || symbol.is_absolute() || !name.starts_with(b"___dtrace_") {
        return Ok(false);
    }
    probe::<ARM>(out, field, object, r)?;
    Ok(true)
}

/// Write what the call of a DTrace probe becomes.
fn probe<const ARM: bool>(out: &mut [u8], field: usize, object: &MachoObject<'_>, r: RelocationInfo) -> Result<()> {
    let name = object.sym_name(&object.symbols[r.symbolnum() as usize]);
    let enabled = name.starts_with(b"___dtrace_isenabled$");
    if (!enabled && !name.starts_with(b"___dtrace_probe$"))
        || (ARM && r.r_type() != ARM64_RELOC_BRANCH26)
        || (!ARM && r.r_type() != X86_64_RELOC_BRANCH)
    {
        bail!("{}: unsupported DTrace relocation", object.name);
    }
    if ARM {
        relocation_field32(out, field, &object.name)?.write_le(if enabled { 0xd2800000 } else { 0xd503201f });
    } else {
        let start = field.checked_sub(1).context("DTrace call has no opcode")?;
        let bytes = out.get_mut(start..field + 4).context("DTrace call exceeds section")?;
        if bytes[0] != 0xe8 {
            bail!("{}: DTrace branch requires CALL", object.name);
        }
        bytes.copy_from_slice(if enabled { &[0x33, 0xc0, 0x90, 0x90, 0x90] } else { &[0x90, 0x0f, 0x1f, 0x40, 0x00] });
    }
    Ok(())
}
