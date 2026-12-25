pub mod arm;

use anyhow::{Context, Result, anyhow, bail};
use bald_macho_name_map::NameMap;
use bald_parallel_write::image::ImageMut;
use std::cell::Cell;

use bald_macho_core::{Arch, Def, Imports, MachoPlacements, OutSec, Placement, is_tlvp_reloc};
use bald_macho_ids::{InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_known_addresses::KnownAddresses;
use bald_macho_loh::{relocation_field, relocation_field32};
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_read::pairs::{Pairing, paired_relocations};
use bald_macho_reloc_field::{Failure, Fixup, Names, arm64, difference, difference::Ends, x86_64};
use bald_macho_reloc_target::{
    RelocTargetContext, check_literal_target, difference_ends, got_extern, reloc_target, section_in_addr,
};
use bald_macho_symbol_errors::places::Overflows;
use bald_macho_types::{
    ARM64_RELOC_BRANCH26, ARM64_RELOC_POINTER_TO_GOT, ARM64_RELOC_SUBTRACTOR, CPU_TYPE_ARM64, CPU_TYPE_X86_64,
    RelocationInfo, X86_64_RELOC_BRANCH, X86_64_RELOC_SUBTRACTOR, X86_64_RELOC_TLV, X86_64_RELOC_UNSIGNED,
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
        kind.is_none_or(|kind| kind == bald_macho_types::S_THREAD_LOCAL_VARIABLES)
    }

    /// A TLV operand addresses a descriptor, not ordinary data. Undefined
    /// imports have no local section to inspect; resolved local definitions
    /// must already have the descriptor section type.
    pub fn validate_tlv(&self, oi: ObjectId, symbol: SymbolId) -> Result<()> {
        let object = &self.objects[oi.index()];
        let entry = &object.symbols[symbol.index()];
        let own = entry.is_defined_sect().then_some(Def::Section {
            obj: oi,
            sect: object.sym_sect[symbol.index()],
            value: entry.n_value,
        });
        let def = if entry.is_weak_def() {
            self.globals.get(&self.symbol_name(oi, symbol)).copied().or(own)
        } else {
            own.or_else(|| self.globals.get(&self.symbol_name(oi, symbol)).copied())
        };
        // An imported TLVP operand must have its descriptor slot. A body
        // patch can introduce this relocation to a pre-existing ordinary import;
        // decline that patch so the full link validates the dylib's symbol kind.
        if def.is_none() && self.imports.names.contains(&self.symbol_name(oi, symbol)) {
            bail!("{}: TLV relocation requires a thread-local import slot", object.name);
        }
        if def.map_or_else(|| entry.is_absolute(), |def| !self.is_tlv_definition(def)) {
            bail!(
                "{}: TLV relocation requires that symbol {} be thread-local",
                object.name,
                String::from_utf8_lossy(object.sym_name(entry))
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

    /// Only content-split C strings resolve an offset through another piece.
    /// A normal symbol displacement remains relative to its selected atom,
    /// even when it points outside that atom or its original input section.
    #[inline]
    fn symbol_plus(&self, oi: ObjectId, symbol: Option<SymbolId>, addend: i64) -> Option<u64> {
        if addend == 0 {
            return None;
        }
        let object = &self.objects[oi.index()];
        let symbol_id = symbol?;
        let sym = &object.symbols[symbol_id.index()];
        if !sym.is_defined_sect() || (sym.is_ext() && (sym.is_weak_def() || object.cputype == CPU_TYPE_X86_64)) {
            return None;
        }
        let value = sym.n_value.wrapping_add_signed(addend);
        let section = &object.sections[object.sym_sect[symbol_id.index()].index()];
        if section.sect_type() != bald_macho_types::S_CSTRING_LITERALS
            || bald_macho_reloc_target::liveness::within_own_atom(section, value)
        {
            return None;
        }
        self.sections.addr_in_input_section(self.out_secs, self.placements, oi, value, section.input_section)
    }
}

/// What the section's last relocation to a symbol found: an address is
/// mostly made by two instructions in a row, each with a relocation.
#[derive(Default)]
struct Last {
    symbol: Cell<Option<SymbolId>>,
    import: Cell<Option<NameId>>,
    address: Cell<Option<u64>>,
    /// Whether the address came from the tables, so is no thread-local
    /// variable's.
    known: Cell<bool>,
}

/// A relocation, and the tables that say what it names.
struct Site<'a, 'c> {
    context: &'c RelocContext<'a>,
    object: ObjectId,
    reloc: RelocationInfo,
    symbol: Option<SymbolId>,
    /// The name dyld looks up.
    import: Option<NameId>,
    last: &'c Last,
}

impl<'a, 'c> Site<'a, 'c> {
    #[inline]
    fn new(context: &'c RelocContext<'a>, object: ObjectId, reloc: RelocationInfo, last: &'c Last) -> Self {
        let symbol = reloc.is_extern().then(|| SymbolId::from_raw(reloc.symbolnum()));
        if symbol.is_none() || last.symbol.get() != symbol {
            let import = symbol.and_then(|symbol| context.import_name(object, symbol));
            last.symbol.set(symbol);
            last.import.set(import);
            // A section's address is this relocation's alone.
            let address = if import.is_some() { None } else { context.known_target(object, reloc) };
            last.address.set(address);
            last.known.set(address.is_some());
        }
        Self { context, object, reloc, symbol, import: last.import.get(), last }
    }

    /// Note a relocation with no known address that may reach a thread-local
    /// variable without being for one.
    #[inline]
    fn look_for_thread_local(&self, arch: Arch) {
        let may_reach = match self.import {
            Some(name) => self.context.imports.tlv.contains_key(&name),
            None => true,
        };
        if may_reach && !is_tlvp_reloc(arch, self.reloc.r_type()) {
            self.context.thread_local.store(true, Relaxed);
        }
    }

    /// The relocation in a section at these addresses in the output and in
    /// the object file.
    #[inline]
    fn fixup(&self, output: u64, input: u64, addend: i64) -> Fixup {
        let r = self.reloc;
        Fixup {
            kind: r.r_type(),
            width: r.field_width(),
            at: r.r_address as usize,
            addend,
            place: output + r.r_address as u64,
            input: input.wrapping_add(r.r_address as u64),
        }
    }
}

impl Names for Site<'_, '_> {
    type Error = anyhow::Error;
    #[inline]
    fn imported(&self) -> bool {
        self.import.is_some()
    }
    fn import_stub(&self) -> u64 {
        self.context.imports.stub[&self.import.expect("an imported name")]
    }
    fn import_slot(&self) -> u64 {
        self.context.imports.got[&self.import.expect("an imported name")]
    }
    #[inline]
    fn weak_stub(&self) -> Option<u64> {
        let stubs = &self.context.imports.weak_stub;
        if stubs.is_empty() {
            return None;
        }
        stubs.get(&self.context.global_name(self.object, self.symbol?)?).copied()
    }
    #[inline]
    fn selector_stub(&self) -> Option<u64> {
        let stubs = &self.context.imports.objc_stub;
        if stubs.is_empty() {
            return None;
        }
        stubs.get(&self.context.global_name(self.object, self.symbol?)?).copied()
    }
    #[inline]
    fn slot(&self) -> Option<u64> {
        self.context.slot::<false>(self.object, self.symbol?)
    }
    #[inline]
    fn thread_slot(&self) -> Option<u64> {
        self.context.slot::<true>(self.object, self.symbol?)
    }
    fn thread_local(&self) -> Result<()> {
        self.symbol.map_or(Ok(()), |symbol| self.context.validate_tlv(self.object, symbol))
    }
    #[inline]
    fn address(&self) -> Result<u64> {
        if let Some(address) = self.last.address.get() {
            return Ok(address);
        }
        let address = reloc_target(&self.context.target_context(), self.object, self.reloc)?;
        self.last.address.set(Some(address));
        Ok(address)
    }
    #[inline]
    fn apart(&self, addend: i64) -> Option<u64> {
        self.context.symbol_plus(self.object, self.symbol, addend)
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
#[inline]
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

/// Store the difference that the SUBTRACTOR `from` and the UNSIGNED `to`
/// state, which has its addend in the field. An FDE's pc_begin, for one, is
/// `func - .` against the section-start label, the field holding -(offset of
/// the field within the section).
fn apply_difference(
    out: &mut [u8],
    context: &RelocContext<'_>,
    (oi, si): (ObjectId, InputSectionId),
    from: RelocationInfo,
    to: RelocationInfo,
    explicit: i64,
) -> Result<()> {
    let obj = &context.objects[oi.index()];
    let sec = &obj.sections[si.index()];
    let ends = match known_ends(context, oi, sec, from, to) {
        Some(ends) => ends,
        None => {
            context.thread_local.store(true, Relaxed);
            difference_ends(&context.target_context(), oi, sec, from, to)?
        }
    };
    let place = i128::from(sec.addr.wrapping_add(from.r_address as u64));
    let subtrahend = obj.symbols.get(from.symbolnum() as usize).filter(|_| from.is_extern());
    let behind = subtrahend.map_or(0, |symbol| place - i128::from(symbol.n_value));
    let behind = if (0..i128::from(sec.size)).contains(&behind) { behind } else { 0 };
    let last = Last::default();
    let (len, names) = (out.len(), Site::new(context, oi, to, &last));
    difference::store(out, from.r_address as usize, from.field_width(), ends, explicit, behind, &names)
        .or_else(|failure| refusal(failure, context, (oi, si), from, 0, len))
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
            anyhow!("{name}: {}-bit LDR/STR at {place:#x} is not {unit}-byte aligned", 8 * unit)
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

/// Relocate section `si`, whose output bytes are `out`. `image` stores the
/// branch thunks this section owns, which lie outside it.
pub fn apply_relocs_arm64(
    out: &mut [u8],
    image: &mut ImageMut<'_>,
    context: &RelocContext<'_>,
    oi: ObjectId,
    si: InputSectionId,
    pl: Placement,
) -> Result<()> {
    let out_secs = context.out_secs;
    let objects = context.objects;
    let obj = &objects[oi.index()];
    let sec = &obj.sections[si.index()];
    let out_addr = out_secs[pl.out_sec.index()].addr + pl.offset;
    let out_len = out.len();
    let last = Last::default();
    let atom = bald_macho_ids::AtomId::new(oi, si);
    let routes = context.thunks.routes(atom);

    // Process in FILE order: a pair's pseudo-entry (ADDEND, SUBTRACTOR)
    // precedes its partner in array order, not by address. An
    // ARM64_RELOC_ADDEND carries an explicit addend for the *next* relocation.
    for paired in paired_relocations(&sec.relocs, obj.cputype) {
        let (idx, r) = (paired.index, paired.reloc);
        let pending_addend = paired.addend();
        let minuend = match paired.pairing {
            Pairing::Single => None,
            Pairing::Subtrahend(minuend) => Some(minuend),
            // Applied with its SUBTRACTOR.
            Pairing::Minuend => continue,
        };

        // ARM64_RELOC_SUBTRACTOR is a pair: (SUBTRACTOR from, UNSIGNED to).
        if let Some(minuend) = minuend {
            let r2 = minuend.context("ARM64_RELOC_SUBTRACTOR without its paired relocation")?;
            apply_difference(out, context, (oi, si), r, r2, pending_addend)?;
            continue;
        }

        got_extern(Arch::Arm64, obj, sec, r)?;
        let names = Site::new(context, oi, r, &last);
        if !last.known.get() {
            names.look_for_thread_local(Arch::Arm64);
        }
        let fixup = names.fixup(out_addr, sec.addr, pending_addend);
        let route = |target| {
            if !routes {
                return Ok(target);
            }
            bald_macho_thunks::route(image, out_secs, context.thunks, (atom, idx), fixup.place, target)
        };
        if let Err(failure) = arm64::apply(out, fixup, &names, route)
            && !dtrace::<true>(out, fixup.at, obj, r)?
        {
            refusal(failure, context, (oi, si), r, fixup.place, out_len)?;
        }
    }
    Ok(())
}

/// Relocate section `si`, whose output bytes are `out`.
pub fn apply_relocs_x86_64(
    out: &mut [u8],
    context: &RelocContext<'_>,
    oi: ObjectId,
    si: InputSectionId,
    pl: Placement,
) -> Result<()> {
    let out_secs = context.out_secs;
    let objects = context.objects;
    let obj = &objects[oi.index()];
    let sec = &obj.sections[si.index()];
    let out_addr = out_secs[pl.out_sec.index()].addr + pl.offset;
    let out_len = out.len();
    let last = Last::default();
    // File order, for the pairing reason documented in apply_relocs_arm64.
    for paired in paired_relocations(&sec.relocs, obj.cputype) {
        let r = paired.reloc;
        let field = r.r_address as usize;
        let minuend = match paired.pairing {
            Pairing::Single => None,
            Pairing::Subtrahend(minuend) => Some(minuend),
            // Applied with its SUBTRACTOR.
            Pairing::Minuend => continue,
        };

        // SUBTRACTOR pair (SUBTRACTOR from, then UNSIGNED to): to - from.
        if let Some(minuend) = minuend {
            let r2 = minuend.context("X86_64_RELOC_SUBTRACTOR without its paired relocation")?;
            apply_difference(out, context, (oi, si), r, r2, 0)?;
            continue;
        }

        got_extern(Arch::X86_64, obj, sec, r)?;
        let names = Site::new(context, oi, r, &last);
        if !last.known.get() {
            names.look_for_thread_local(Arch::X86_64);
        }
        let fixup = names.fixup(out_addr, sec.addr, 0);
        if let Err(failure) = x86_64::apply(out, fixup, &names)
            && !dtrace::<false>(out, field, obj, r)?
        {
            refusal(failure, context, (oi, si), r, fixup.place, out_len)?;
        }
    }
    Ok(())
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
    Ok(true)
}
