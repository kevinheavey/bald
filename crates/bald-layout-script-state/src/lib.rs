use anyhow::Result;
use bald_input_types::InputSectionId;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{Placement, Segment};
use bald_layout_script_empty::EmptySections;
use bald_layout_script_loadaddr::settled::{Read, Settled};
use bald_layout_script_types::{
    LinkerMade, MemoryRegionUsage, ReplayOut, ScriptDataSite, ScriptDot, ScriptSecPlan, ScriptWrite,
};
use bald_script_claim::Claim;
use bald_script_env::{BaseEnv, DotProvenance, SectionRef};
use bald_script_expr::{AssignId, eval::SymbolSection};
use bald_script_sections::Sections;
use bald_script_symbol_types::snapshots::{Region, SectionSnapshot};
use rustc_hash::FxHashMap;
pub struct LayoutEnv<'a> {
    pub relocatable: bool,
    pub assignment: Option<&'a [u8]>,
    pub defined_at: Option<(AssignId, &'a bald_script_early::SortedFacts)>,
    pub sc: &'a Sections,
    pub dot: u64,
    pub dot_section: Option<usize>,
    pub syms: &'a FxHashMap<Vec<u8>, u64>,
    pub sym_sections: &'a FxHashMap<Vec<u8>, SymbolSection>,
    pub previous: Option<ScriptSymbols<'a>>,
    pub asserts: Option<&'a std::cell::RefCell<Vec<Vec<u8>>>>,
    pub body: &'a FxHashMap<Vec<u8>, (u64, SymbolSection)>,
    pub outsecs: &'a [OutputSection],
    /// Finds `outsecs` by name.
    pub names: &'a bald_layout_script_empty::names::SectionNames,
    pub placed: &'a [bool],
    pub regions: &'a [Region],
    pub prev: &'a FxHashMap<Vec<u8>, SectionSnapshot>,
    pub objsyms: &'a FxHashMap<Vec<u8>, ObjSym>,
    pub relro_end: &'a std::cell::Cell<Option<(u64, u64, u64)>>,
    pub dataseg: &'a std::cell::Cell<Option<(u64, u64)>>,
    pub prev_relro_len: Option<bald_script_relro_types::RelroAdjustment>,
    pub headers_used: &'a std::cell::Cell<bool>,
    pub headers_size: u64,
    pub page: u64,
    pub empty: &'a EmptySections,
    /// Load addresses this pass has settled.
    pub loads: Option<&'a Settled>,
}
#[derive(Clone, Copy)]
pub struct ScriptSymbols<'a> {
    pub values: &'a FxHashMap<Vec<u8>, u64>,
    pub sections: &'a FxHashMap<Vec<u8>, SymbolSection>,
}
#[derive(Clone, Copy)]
pub enum ObjSym {
    Abs(u64),
    Undefined(u64),
    Output(OutputSectionId, u64),
    // GNU ld's `.TOC.`, which rounds the start of `.got` or an earlier `.toc` down to 256 bytes.
    Toc(OutputSectionId, Option<OutputSectionId>),
    // A linker bound, and whether the link references it so DEFINED holds.
    Bound(bald_layout_script_bounds::Bound, bool),
    Common { sec: OutputSectionId, off: u64, val: u64 },
    Sec { sec: OutputSectionId, off: u64, input: InputSectionId, val: u64 },
    Merged { sec: OutputSectionId, off: u64, block: Option<u32>, base: u64 },
    DefinedOnly,
    // GNU ld: defined in an input section the link dropped (`/DISCARD/`, GC):
    // it reads as 0, yet DEFINED holds, as for a kept definition.
    Discarded,
}
#[cfg(target_pointer_width = "64")]
const _: () = core::assert!(std::mem::size_of::<ObjSym>() == 32);
impl ObjSym {
    /// A native definition, or a bound or `.TOC.` the link's references define.
    pub fn kept(&self) -> bool {
        matches!(
            self,
            Self::Sec { .. }
                | Self::Common { .. }
                | Self::Merged { .. }
                | Self::Discarded
                | Self::Toc(..)
                | Self::Bound(_, true)
        )
    }
    /// `Bound::settled` for a bound.
    pub fn settle(&mut self, outsecs: &[OutputSection], ends: (u64, u64, u64)) {
        if let Self::Bound(bound, _) = self {
            *bound = bound.settled(outsecs, ends);
        }
    }
    pub fn value(&self, outsecs: &[OutputSection]) -> Option<u64> {
        Some(match *self {
            ObjSym::DefinedOnly => return None,
            ObjSym::Abs(v) | ObjSym::Undefined(v) => v,
            ObjSym::Discarded => 0,
            ObjSym::Bound(bound, _) => bound.value(outsecs),
            ObjSym::Toc(got, toc) => {
                bald_elf_ppc64::toc_pointer(outsecs[got].addr, toc.map(|toc| outsecs[toc].addr), false)
            }
            ObjSym::Sec { sec, off, .. }
            | ObjSym::Common { sec, off, .. }
            | ObjSym::Merged { sec, off, .. }
            | ObjSym::Output(sec, off) => outsecs[sec].addr.wrapping_add(off),
        })
    }
}
/// Keep COMMON expression values in step with the preceding replay pass.
pub fn refresh_common_symbols(symbols: &mut FxHashMap<Vec<u8>, ObjSym>, block: Option<(OutputSectionId, u64)>) {
    let Some((section, base)) = block else { return };
    for symbol in symbols.values_mut() {
        if let ObjSym::Common { sec, off, val } = symbol
            && *sec == section
        {
            *off = base + *val;
        }
    }
}
/// Refresh offsets only for script-read section-relative symbols.
pub fn refresh_objsyms(objsyms: &mut FxHashMap<Vec<u8>, ObjSym>, placements: &[&mut [Placement]]) {
    for sym in objsyms.values_mut() {
        if let ObjSym::Sec { sec, off, input, val } = sym
            && let Some(p) = placements.get(input.file().index()).and_then(|file| file.get(input.section().index()))
            && let Some(output) = p.out_sec.output_section()
        {
            // A CLASS spill moves inputs between outputs too.
            *sec = output;
            *off = p.offset + *val;
        }
    }
}
/// Script merge offsets follow the preceding pass's replayed block bases.
pub fn refresh_merged_symbols(symbols: &mut FxHashMap<Vec<u8>, ObjSym>, bases: &[(u32, OutputSectionId, u64)]) {
    if bases.is_empty() {
        return;
    }
    for symbol in symbols.values_mut() {
        if let ObjSym::Merged { block: Some(block), base, off, sec } = symbol
            && let Some((_, output, next)) = bases.iter().find(|(id, ..)| id == block)
        {
            *sec = *output;
            *off = off.wrapping_sub(*base).wrapping_add(*next);
            *base = *next;
        }
    }
}
/// Evaluate constant script and command-line symbols as MEMORY dependencies.
pub fn evaluate_memory_regions(
    sections: &Sections,
    page: u64,
    symbols: &FxHashMap<Vec<u8>, ObjSym>,
) -> Result<Vec<Region>> {
    let values = bald_script_memory::evaluate_defined(
        sections,
        page,
        &|name| match symbols.get(name) {
            Some(ObjSym::Abs(value)) => Some(*value),
            Some(ObjSym::Discarded) => Some(0),
            _ => None,
        },
        &|name| symbols.get(name).is_some_and(|symbol| !matches!(symbol, ObjSym::Undefined(_))),
    )?;
    Ok(sections
        .regions()
        .iter()
        .zip(values)
        .map(|(region, (origin, length))| Region { name: region.name.clone(), origin, length, cursor: origin })
        .collect())
}
impl LayoutEnv<'_> {
    /// GNU ld runs an assignment that reads its own name only in its final
    /// phase, so a value an earlier pass gave it is no definition: only an
    /// input's (`input`, which readers before the assignment see too), or
    /// another statement's, defines the name it reads.
    fn self_read(&self, name: &[u8], input: bool) -> bool {
        !self.sc.lld
            && (input || self.assignment == Some(name))
            && !self.syms.contains_key(name)
            && self.objsyms.get(name).is_some_and(|symbol| !matches!(symbol, ObjSym::DefinedOnly)) == input
            && self.self_only(name)
    }
    fn self_only(&self, name: &[u8]) -> bool {
        !self.sc.cli_defined.contains(false, name) && self.sc.assigns_from_itself(name)
    }
    pub fn capture_type_choice(
        &self,
        choices: &std::cell::RefCell<Option<Box<bald_script_type_choices::Choices>>>,
        id: Option<AssignId>,
        expr: &bald_script_expr::Expr,
    ) {
        let Some(id) = id.filter(|&id| self.sc.lld && bald_script_type_choices::observes(self.sc, id, expr)) else {
            return;
        };
        let rollback = self.effect_checkpoint();
        let assertions = self.asserts.map(|seen| seen.borrow().len());
        let selected = bald_script_type_choices::source(expr, self).map(|name| name.cloned());
        rollback.into_iter().for_each(|rollback| rollback());
        if let Some((seen, len)) = self.asserts.zip(assertions) {
            seen.borrow_mut().truncate(len);
        }
        if let Ok(selected) = selected {
            choices.borrow_mut().get_or_insert_with(Default::default).insert(id, selected);
        }
    }
    fn region_field<const ORIGIN: bool>(&self, name: &[u8]) -> Option<u64> {
        if !self.sc.lld || self.empty.memory_cursor.is_some() {
            return self.region(name).map(|(start, length)| if ORIGIN { start } else { length });
        }
        bald_script_memory::field_at_runtime(
            self.sc,
            self.page,
            self.dot,
            self.headers_size,
            name,
            ORIGIN,
            &|name| {
                self.body.get(name).map(|&(value, _)| value).or_else(|| {
                    bald_script_symbol_types::offsets::Lookup {
                        current: self.syms,
                        previous: self.previous.map(|symbols| symbols.values),
                        assignment: self.assignment,
                    }
                    .value(name, || self.objsyms.get(name).and_then(|symbol| symbol.value(self.outsecs)))
                })
            },
            &|name| {
                self.sc.cli_defined.contains(self.sc.lld, name)
                    || self.body.contains_key(name)
                    || self.syms.contains_key(name)
                    || self.objsyms.get(name).is_some_and(|symbol| !matches!(symbol, ObjSym::Undefined(_)))
            },
        )
        .ok()
        .flatten()
    }
    /// Whether the pass will not change what this read gives, unless
    /// `Settled::forget` is told.
    fn fixed(&self, read: Read<'_>) -> bool {
        let placed = |index: usize| self.placed.get(index) == Some(&true);
        let primary = |name: &[u8]| self.placed_section(name).is_some();
        match read {
            Read::Symbol(name) => self.assignment != Some(name) && self.syms.contains_key(name),
            Read::Section(name) => primary(name) || self.empty.listed.contains_key(name),
            Read::LoadAddress(name) => primary(name) || self.empty.load_addresses.contains_key(name),
            Read::Alignment(name) => self.names.find(self.outsecs, name, |_| true).is_some_and(placed),
            Read::Output(index) => placed(index),
        }
    }
    fn placed_section(&self, name: &[u8]) -> Option<&OutputSection> {
        self.named(name, |index| self.placed.get(index) == Some(&true) && self.outsecs[index].script_name_primary)
    }
    /// The first output section of this name that `accept` takes.
    fn named(&self, name: &[u8], accept: impl Fn(usize) -> bool) -> Option<&OutputSection> {
        self.names.find(self.outsecs, name, accept).map(|index| &self.outsecs[index])
    }
}
#[inline(always)]
fn defined(env: &LayoutEnv<'_>, name: &[u8]) -> bool {
    if env.sc.cli_defined.contains(env.sc.lld, name) {
        return true;
    }
    if let Some(value) = env.defined_at.and_then(|(id, facts)| bald_script_early::observed_defined(facts, id, name)) {
        // Opening facts may describe INSERT assignments that execute later
        // in layout order. GNU DEFINED needs this pass's writes or actual
        // input definitions; a self-default also excludes DSO placeholders.
        let self_default = env.assignment == Some(name);
        let symbol = env.objsyms.get(name);
        // `_GLOBAL_OFFSET_TABLE_` and `_DYNAMIC` too are defined before layout.
        let native =
            symbol.is_some_and(|symbol| symbol.kept() || !self_default && matches!(symbol, ObjSym::Output(..)));
        if (self_default || !env.sc.lld)
            && !native
            && !symbol.is_some_and(|s| matches!(s, ObjSym::Abs(_)) || !self_default && matches!(s, ObjSym::DefinedOnly))
            && !env.syms.contains_key(name)
            && !env.body.contains_key(name)
        {
            return false;
        }
        // Native definitions remain visible after input resolution. Later
        // script/CLI absolute values must still obey the recorded order.
        return value || !env.sc.lld && (native || env.syms.contains_key(name) || env.body.contains_key(name));
    }
    env.sc.cli_defined.contains(env.sc.lld, name)
        || env.body.contains_key(name)
        || env.syms.contains_key(name)
        || env.objsyms.get(name).is_some_and(|symbol| !matches!(symbol, ObjSym::Bound(_, false) | ObjSym::Undefined(_)))
}
impl BaseEnv for LayoutEnv<'_> {
    fn section_ref_processed(&self, section: &SectionRef) -> bool {
        match section {
            SectionRef::Output(index) => self.placed.get(*index as usize) == Some(&true),
            SectionRef::Name(name) => self.section_vma_processed(name),
            SectionRef::Undefined => false,
        }
    }
    fn assignment_name(&self) -> Option<&[u8]> {
        self.assignment
    }
    fn lld(&self) -> bool {
        self.sc.lld
    }
    fn effect_checkpoint(&self) -> Option<Box<dyn FnOnce() + '_>> {
        Some(bald_script_env::cell_checkpoint(self.relro_end, self.dataseg, self.headers_used))
    }
    fn dot(&self) -> u64 {
        self.dot
    }
    fn dot_section(&self) -> Option<bald_script_env::SectionRef> {
        self.dot_section.map(|i| bald_script_env::SectionRef::Output(i as u32))
    }
    fn segment_start(&self, name: &str) -> Option<u64> {
        self.sc.overrides().segment(name)
    }
    fn defers(&self, name: &[u8]) -> bool {
        // Forward reads defer during convergence; names still missing after settling fail.
        self.asserts.is_some() && self.sc.assigns(name) && !self.self_read(name, false)
    }
    fn note_assert(&self, msg: &[u8]) -> bool {
        match self.asserts {
            Some(seen) => {
                seen.borrow_mut().push(msg.to_vec());
                false
            }
            None => true,
        }
    }
    fn dot_provenance(&self) -> DotProvenance {
        let Some(owner) = self.dot_section() else { return DotProvenance::Absolute };
        if self.relocatable
            && self.sc.lld
            && bald_script_symbol_types::offsets::unplaced(&owner, self.outsecs, self.placed)
        {
            DotProvenance::EarlyOffset(owner)
        } else {
            DotProvenance::Address(owner)
        }
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        // A script assignment outranks an object's definition, as in ld.
        if let Some((v, _)) = self.body.get(name) {
            return Some(*v);
        }
        if self.self_read(name, false) {
            return None;
        }
        bald_script_symbol_types::offsets::Lookup {
            current: self.syms,
            previous: self.previous.map(|symbols| symbols.values).filter(|_| !self.self_read(name, true)),
            assignment: self.assignment,
        }
        .value(name, || self.objsyms.get(name).and_then(|symbol| symbol.value(self.outsecs)))
    }
    fn defined(&self, name: &[u8]) -> bool {
        defined(self, name)
    }
    fn symbol_section(&self, name: &[u8]) -> Option<SectionRef> {
        self.symbol_provenance(name).0
    }
    fn symbol_from_dot(&self, name: &[u8]) -> bool {
        let (section, origin) = self.symbol_provenance(name);
        matches!(origin, bald_script_env::SymbolOrigin::Dot | bald_script_env::SymbolOrigin::Offset)
            || section.is_none() && bald_script_locations::is_location(self.sc, name)
    }
    #[expect(clippy::wildcard_enum_match_arm)]
    fn symbol_provenance(&self, name: &[u8]) -> (Option<SectionRef>, bald_script_env::SymbolOrigin) {
        use bald_script_env::SymbolOrigin;
        let relative = |section: &SymbolSection| match section {
            SymbolSection::Section(name) => (Some(name.clone()), SymbolOrigin::Ordinary),
            SymbolSection::Input(name) => (Some(name.clone()), SymbolOrigin::Input),
            SymbolSection::BodyDot(name) => (Some(name.clone()), SymbolOrigin::Dot),
            SymbolSection::DotIn(name) if self.relocatable && self.sc.lld => (Some(name.clone()), SymbolOrigin::Offset),
            SymbolSection::DotIn(s) if bald_script_locations::gnu_sectioned(self.sc, name) => {
                (Some(s.clone()), SymbolOrigin::Ordinary)
            }
            _ => (None, SymbolOrigin::Ordinary),
        };
        if let Some((_, section)) = self.body.get(name) {
            return relative(section);
        }
        if self.syms.contains_key(name) {
            return self.sym_sections.get(name).map_or((None, SymbolOrigin::Ordinary), relative);
        }
        if self.assignment != Some(name)
            && let Some(section) = self.previous.and_then(|p| p.sections.get(name))
            && !self.self_read(name, true)
        {
            return relative(section);
        }
        if let Some(object) = self.objsyms.get(name) {
            let section = match object {
                ObjSym::Abs(_) | ObjSym::DefinedOnly | ObjSym::Discarded => None,
                ObjSym::Bound(b, _) => b.section(self.outsecs).map(|sec| SectionRef::Output(sec.index() as u32)),
                ObjSym::Undefined(_) => Some(SectionRef::Undefined),
                ObjSym::Sec { sec, .. }
                | ObjSym::Common { sec, .. }
                | ObjSym::Merged { sec, .. }
                | ObjSym::Toc(sec, _)
                | ObjSym::Output(sec, _) => Some(SectionRef::Output(sec.index() as u32)),
            };
            let origin = if matches!(
                object,
                ObjSym::Sec { .. } | ObjSym::Common { .. } | ObjSym::Merged { .. } | ObjSym::Undefined(_)
            ) {
                SymbolOrigin::Input
            } else {
                SymbolOrigin::Ordinary
            };
            return (section, origin);
        }
        self.previous.and_then(|p| p.sections.get(name)).map_or((None, SymbolOrigin::Ordinary), relative)
    }
    fn sane_expr(&self) -> bool {
        self.sc.sane_expr()
    }
    fn relro_enabled(&self) -> bool {
        // lld's DATA_SEGMENT_RELRO_END ignores -z norelro. GNU ld adjusts
        // DATA_SEGMENT_ALIGN for RELRO only in a script that ends the region.
        self.sc.lld || !self.sc.z.norelro && self.sc.marks_relro_end()
    }
    fn section_identity(&self, name: &[u8]) -> bald_script_env::SectionRef {
        self.names
            .find(self.outsecs, name, |index| self.outsecs[index].script_name_primary)
            .map_or_else(|| name.into(), |index| bald_script_env::SectionRef::Output(index as u32))
    }
    fn section_ref(&self, section: &bald_script_env::SectionRef) -> Option<(u64, u64)> {
        match section {
            bald_script_env::SectionRef::Undefined => Some((0, 0)),
            bald_script_env::SectionRef::Name(name) => {
                self.empty.listed.get(name.as_bytes()).map(|&(address, _)| (address, 0)).or_else(|| self.section(name))
            }
            bald_script_env::SectionRef::Output(index) => self.outsecs.get(*index as usize).map(|output| {
                if output.size != 0 {
                    return (output.addr, output.size);
                }
                match self.empty.made_align(&output.name) {
                    Some(align) => (output.addr.next_multiple_of(align), 0),
                    _ => (output.addr, output.size),
                }
            }),
        }
    }
    fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
        self.placed_section(name)
            .map(|o| match self.empty.made_align(name) {
                Some(align) if o.size == 0 => (o.addr.next_multiple_of(align), 0),
                _ => (o.addr, o.size),
            })
            .or_else(|| self.empty.listed.get(name).map(|&(a, _)| (a, 0)))
            .or_else(|| self.prev.get(name).map(|section| (section.address, section.size)))
            // First-pass forward reference: section_exists checked the name; measure next pass.
            .or(Some((0, 0)))
    }
    fn section_exists(&self, name: &[u8]) -> bool {
        // `ALIGNOF(NEXT_SECTION)` names whatever section comes next.
        self.prev.contains_key(name)
            || self.named(name, |_| true).is_some()
            || if self.sc.lld { self.sc.describes(name) } else { self.sc.output(name).is_some() }
            // Always-made backend sections exist even when no optional section was retained.
            || self.empty.made_align(name).is_some()
    }
    fn section_has_at(&self, name: &[u8]) -> bool {
        self.sc.output(name).is_some_and(|output| output.at.is_some())
    }
    fn section_vma_processed(&self, name: &[u8]) -> bool {
        self.placed_section(name).is_some() || self.empty.listed.contains_key(name)
    }
    fn section_lma(&self, name: &[u8], scope: Option<&SectionRef>) -> Option<u64> {
        if !self.sc.lld
            && let Some(at) = self.sc.output(name).and_then(|output| output.at.as_ref())
        {
            let fixed = |read: Read<'_>| self.fixed(read);
            return bald_layout_script_loadaddr::evaluate(
                at,
                self,
                scope,
                &|name| self.sc.output(name).and_then(|output| output.at.as_ref()),
                &|| self.sc.loadaddr_is_stable(name),
                self.loads.map(|loads| (loads, &fixed as _)),
            );
        }
        if bald_layout_script_loadaddr::own_body(self.sc.lld, scope, name, &|i| self.outsecs[i].name.as_ref() == name) {
            // A description no input matched still has an address in its body.
            return (self.prev.get(name).map(|s| s.load_address))
                .or_else(|| self.placed_section(name).map(|o| o.addr))
                .or_else(|| self.empty.load_addresses.get(name).copied());
        }
        if self.relocatable && self.sc.lld {
            return self.section(name).map(|(address, _)| address);
        }
        if self.sc.lld
            && self
                .named(name, |i| self.outsecs[i].flags & bald_elf_types::SHF_TLS != 0 && self.outsecs[i].is_nobits())
                .is_some()
        {
            let has_load = if self.sc.phdrs().is_empty() {
                false
            } else {
                let order: Vec<_> = (0..self.outsecs.len())
                    .map(bald_layout_merge_types::OutputSectionId::from_usize_unchecked)
                    .collect();
                bald_layout_script_phdr_members::load_members_with_anchors(self.sc, self.outsecs, &order, &[])
                    .ok()
                    .is_some_and(|m| {
                        self.outsecs.iter().position(|o| o.name.as_ref() == name).is_some_and(|i| m.owners[i].is_some())
                    })
            };
            if !has_load {
                return self.section(name).map(|(address, _)| address);
            }
        }
        self.placed_section(name)
            .map(|o| {
                if self.relocatable && self.sc.default_precedes && o.script_index().is_none() { 0 } else { o.lma.get() }
            })
            .or_else(|| self.empty.load_addresses.get(name).copied())
            .or_else(|| self.prev.get(name).map(|section| section.load_address))
            .or(Some(0))
    }
    fn note_relro_end(&self, raw: u64, rounded: u64, prefix_end: u64) {
        self.relro_end.set(Some((raw, rounded, prefix_end)));
    }
    fn note_data_segment(&self, addr: u64, max_page: u64) {
        self.dataseg.set(Some((addr, max_page)));
    }
    fn data_segment_page_size(&self) -> u64 {
        self.dataseg.get().map_or(self.page, |(_, max)| max)
    }
    fn relro_adjustment(&self) -> Option<bald_script_relro_types::RelroAdjustment> {
        self.prev_relro_len
    }
    fn region_origin(&self, name: &[u8]) -> Option<u64> {
        self.region_field::<true>(name)
    }
    fn region_length(&self, name: &[u8]) -> Option<u64> {
        self.region_field::<false>(name)
    }
    fn region(&self, name: &[u8]) -> Option<(u64, u64)> {
        let name = self.sc.region_of(name);
        self.regions
            .iter()
            .find(|r| r.name == name)
            .map(|r| (r.origin, r.length))
            .or_else(|| bald_script_decls::undeclared_region(name, self.sc.lld, &self.sc.lazy_warnings))
    }
    fn section_align(&self, name: &[u8]) -> Option<u64> {
        // GNU ld's, which LLD 23 rejects: no reason to refuse its default scripts.
        if name == b"NEXT_SECTION" {
            return self.empty.next_section.map(|index| self.outsecs[index].align);
        }
        let made = self.empty.made_align(name);
        let defaults = self.sc.default_precedes || self.sc.insert().is_some();
        self.named(name, |_| true)
            .map(|o| bald_layout_script_bounds::alignment(o, made, defaults))
            .or_else(|| self.empty.alignments.get(name).copied())
            .or(made)
            .or_else(|| {
                bald_script_empty_policy::forward_alignment(
                    self.sc,
                    name,
                    self,
                    self.outsecs.iter().filter_map(|o| o.script_index()),
                )
            })
            // Listed but not reached yet: the next pass has it.
            .or_else(|| self.sc.describes(name).then_some(u64::from(self.sc.lld)))
    }
    fn note_headers_read(&self) {
        self.headers_used.set(true);
    }
    fn headers_size(&self) -> u64 {
        self.headers_size
    }
    fn max_page_size(&self) -> u64 {
        self.page
    }
    fn common_page_size(&self) -> u64 {
        self.sc.common_page_size()
    }
}
/// Script and symbol inputs shared by replacing and INSERT layout walks.
#[derive(Clone, Copy)]
pub struct ScriptLayoutInputs<'a> {
    pub early_defined: Option<&'a bald_script_early::SortedFacts>,
    pub sections: &'a Sections,
    pub order: &'a [OutputSectionId],
    /// `bald_layout_script_empty::headers::by_command` of the outputs at the walk's start.
    pub by_command: &'a [(usize, OutputSectionId)],
    pub script_dots: &'a [ScriptDot],
    pub object_symbols: &'a FxHashMap<Vec<u8>, ObjSym>,
    // Unused PROVIDEs are not evaluated, allowing PROVIDE(a = missing).
    pub provided_symbols: &'a rustc_hash::FxHashSet<bald_script_expr::AssignId>,
    pub base: u64,
    pub page: u64,
    /// Where LOAD segments end: `-z separate-code`, and lld's permission rule.
    pub segments: bald_layout_placement::SegmentRules,
    /// Raw output does not allocate NOLOAD storage, including MEMORY cursors.
    pub headerless: bool,
    /// Interpreter/PT_PHDR or SIZEOF_HEADERS requests loaded headers when they fit.
    pub load_headers: bool,
    pub always_made: &'static [(&'static [u8], u64)],
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelroBounds {
    /// DATA_SEGMENT_ALIGN's cursor, before intervening dot assignments.
    pub data_start: u64,
    pub start: u64,
    pub content_end: u64,
    pub prefix_end: u64,
    pub region_end: u64,
    /// The largest alignment of a section in the region.
    pub align: u64,
}
pub struct PassResult {
    pub address_diagnostics: Vec<(bool, String)>,
    pub segments: Vec<Segment>,
    pub file_offset: u64,
    pub image_end: u64,
    pub symbols: FxHashMap<Vec<u8>, u64>,
    pub symbol_sections: FxHashMap<Vec<u8>, SymbolSection>,
    pub relro: Option<RelroBounds>,
    /// What replaying the script's section bodies produced this pass.
    pub replayed: Replayed,
    pub regions: Vec<MemoryRegionUsage>,
    pub assigned_regions: Vec<Option<usize>>,
    /// False ASSERTs; only the settled pass decides (e.g. kernel SRSO alias checks).
    pub assertion_failures: Vec<Vec<u8>>,
}
/// The bytes and marks a pass's replay of the script's sections produced.
#[derive(Default)]
pub struct Replayed {
    pub type_choices: Option<Box<bald_script_type_choices::Choices>>,
    pub empty: EmptySections,
    pub dots: Vec<ScriptDot>,
    pub data: Vec<ScriptDataSite>,
    pub fills: Vec<ScriptWrite>,
    pub bases: bald_layout_script_types::BlockBases,
    /// The first `. = <expr>` moving the counter backwards.
    pub moved_back: Option<(OutputSectionId, u64, u64)>,
    pub counters: Vec<u64>,
}
impl Replayed {
    /// Replay results retain (input, host, offset); notes/EH honor pattern positions, slots require zero.
    pub fn collect(
        replay: Vec<ReplayOut>,
        outsecs: &[OutputSection],
        commons_base: Option<(OutputSectionId, u64)>,
        absorbed: &[(OutputSectionId, usize, u64)],
        linker_made: &[LinkerMade],
    ) -> Result<Self> {
        let mut combined = Self::default();
        combined.bases.commons = commons_base;
        for &(id, within, offset) in absorbed {
            if id.index() != within {
                continue;
            }
            let size = linker_made.iter().find(|m| m.id == Some(id)).map_or(0, |m| m.size);
            if size != 0 && size < outsecs[within].size {
                combined.bases.linker_contents.push((id, offset, offset + size));
            }
            if offset == 0 || size == 0 {
                continue;
            }
            let name = &outsecs[within].name;
            if **name != *b".eh_frame" && **name != *b".got" && !bald_layout_script_types::metadata_name(name) {
                return Err(bald_error::unsupported(format!(
                    "linker script: {}: the linker's own {0} contents must come first in it, \
                     before any input section or data",
                    String::from_utf8_lossy(name)
                )));
            }
            if **name == *b".eh_frame" {
                combined.bases.eh_frame = offset;
            }
        }
        for mut section in replay {
            combined.moved_back = combined.moved_back.or(section.moved_back);
            combined.counters.append(&mut section.counters);
            combined.dots.append(&mut section.dots);
            combined.data.append(&mut section.data);
            combined.bases.merged.append(&mut section.merged);
            for fill in section.fills {
                if !outsecs[fill.out_sec].is_nobits() {
                    combined.fills.push(fill);
                }
            }
        }
        Ok(combined)
    }
}
/// A script command or output section in walk order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// Run command i: assignment, assertion, or an output that placed nothing.
    Command(usize),
    /// An orphan has no script command.
    Section { output: OutputSectionId, command: Option<usize> },
}
pub struct PassInputs<'a> {
    /// Converging LOAD reservation; zero for raw expression-only walks.
    pub reserved_loads: u64,
    pub empty_retention: bald_script_empty_policy::Retention,
    pub layout: ScriptLayoutInputs<'a>,
    pub plans: &'a [ScriptSecPlan],
    /// Where each output's plan is in `plans`, once one is sought.
    pub plan_indices: std::cell::OnceCell<Vec<u32>>,
    /// Orphan predecessor command (see order_keys); -1 means before the script.
    pub anchors: &'a [i64],
    pub dots: &'a FxHashMap<AssignId, u64>,
    pub previous_sections: &'a FxHashMap<Vec<u8>, SectionSnapshot>,
    pub previous_relro_len: Option<bald_script_relro_types::RelroAdjustment>,
    /// Previous symbols supply forward-reference values, as in ld.
    pub previous_symbols: Option<ScriptSymbols<'a>>,
    pub headers_size: u64,
    pub assign_addresses: bool,
    /// ET_REL layout: backend header-address policy applies and no segments emit.
    pub relocatable: bool,
    pub lld: bool,
    /// Per-section linker-added tails (e.g. thunk groups), invisible to body replay.
    pub injected_tails: &'a [u64],
    /// The linker-made sections' sizes before the walk (see `LinkerMade`).
    pub linker_made: &'a [LinkerMade],
    /// A missing memory region is an error, not a warning (--no-check-sections).
    pub check_sections: bool,
}
pub fn region_index(sections: &Sections, regions: &[Region], name: &[u8]) -> Result<usize> {
    let resolved = sections.region_of(name);
    regions.iter().position(|region| region.name == resolved).ok_or_else(|| {
        bald_error::implementation::message(format!(
            "linker script: no memory region `{}`",
            String::from_utf8_lossy(name)
        ))
    })
}
/// Explicit >, or AT> supplying VMA without an address/>; excludes attribute picks.
pub fn declared_region(
    sections: &Sections,
    regions: &[Region],
    output: &bald_script_sections::OutputSection,
) -> Result<Option<usize>> {
    let load = output.lma_region.as_deref().filter(|_| !sections.lld && output.addr.is_none());
    let name = output.region.as_deref().or(load);
    name.map(|name| region_index(sections, regions, name)).transpose()
}
impl<'a> PassInputs<'a> {
    pub fn plan(&self, section: usize) -> Option<&'a ScriptSecPlan> {
        let indices = self.plan_indices.get_or_init(|| {
            let count = self.plans.iter().map(|plan| plan.out_sec.index() + 1).max().unwrap_or(0);
            let mut indices = vec![u32::MAX; count];
            for (at, plan) in self.plans.iter().enumerate().rev() {
                indices[plan.out_sec.index()] = at as u32;
            }
            indices
        });
        self.plans.get(*indices.get(section)? as usize)
    }
    /// GNU's `*default*` region alone places a full script's sections.
    pub fn gnu_default_region(&self, regions: bool) -> bool {
        let sections = self.layout.sections;
        !self.lld && !self.relocatable && !regions && !sections.default_precedes && sections.insert().is_none()
    }
    pub fn default_owned_section(&self, command: Option<usize>, output: &OutputSection) -> bool {
        !self.lld
            && self.layout.sections.default_precedes
            && (command.is_none() && output.script_index().is_none()
                || command
                    .and_then(|ci| self.layout.sections.commands()[ci].output())
                    .is_some_and(|description| description.ordering_fragment))
    }
    pub fn removed_addressed_output(&self, section: OutputSectionId, output: &OutputSection) -> bool {
        !self.lld
            && output.size == 0
            && self.stripped_output(section.index(), output)
            && bald_layout_script_types::output_description(self.layout.sections, output)
                .is_some_and(|description| description.addr.is_some() && !self.body_symbols(description))
    }
    pub fn body_symbols(&self, output: &bald_script_sections::OutputSection) -> bool {
        output
            .body
            .iter()
            .filter_map(bald_script_sections::SecCommand::assign)
            .any(|assignment| !assignment.is_dot() && !self.unused_provide(assignment))
    }
    pub fn definition_facts(&self, id: Option<AssignId>) -> Option<(AssignId, &bald_script_early::SortedFacts)> {
        id.zip(self.layout.early_defined)
    }
    #[inline]
    pub fn resumes_counter(&self, section: OutputSectionId, outputs: &[OutputSection]) -> bool {
        (outputs[section].flags & bald_elf_types::SHF_ALLOC == 0
            || (!self.lld && outputs[section].inputs.binary_only()))
            && (self.lld || !outputs[section].allocated_script_inputs())
    }
    #[inline]
    pub fn unused_provide(&self, assignment: &bald_script_expr::Assign) -> bool {
        if !assignment.provide {
            return false;
        }
        let selected = self.layout.provided_symbols.contains(&assignment.id);
        !bald_script_early::provide_used(self.layout.early_defined, assignment.id, selected)
            || !selected && !self.layout.sections.effective_assignments().any(|a| a.id == assignment.id)
    }
    pub fn stripped_reference(&self, section: &SymbolSection, outsecs: &[OutputSection]) -> Option<usize> {
        let reference = match section {
            SymbolSection::Section(reference)
            | SymbolSection::Input(reference)
            | SymbolSection::BodyDot(reference)
            | SymbolSection::DotIn(reference) => reference,
            SymbolSection::Absolute | SymbolSection::Dot => return None,
        };
        let index = match reference {
            bald_script_env::SectionRef::Output(index) => Some(*index as usize),
            bald_script_env::SectionRef::Name(name) => {
                outsecs.iter().position(|output| output.script_name_primary && output.name.as_ref() == name.as_bytes())
            }
            bald_script_env::SectionRef::Undefined => None,
        };
        index.filter(|&index| self.stripped_empty_section(index, &outsecs[index]))
    }
    pub fn empty_backend_orphan(&self, output: &OutputSection) -> bool {
        !self.lld
            && output.size == 0
            && output.backend_metadata.produced()
            && output.script_index().is_none()
            && self.layout.always_made.iter().any(|&(name, _)| name == output.name.as_ref())
    }
    pub fn restore_empty_cursor(
        &self,
        (section, plan): (usize, Option<&ScriptSecPlan>),
        output: &OutputSection,
        unused: impl Fn(AssignId) -> bool,
    ) -> bool {
        !(self.lld && output.inputs.any())
            && (self.lld
                || bald_layout_script_types::output_description(self.layout.sections, output)
                    .is_none_or(|o| o.addr.is_none()))
            && self.can_strip_empty(output)
            && self.stripped_empty_plan(section, output, plan)
            && plan.is_none_or(|plan| {
                plan.items.iter().all(|item| {
                    item.input_like()
                        || matches!(item, bald_layout_script_types::ScriptItem::Symbol { id } if unused(*id))
                }) || plan.items.iter().all(|item| item.assignment_only_or_absent(self.linker_made))
            })
    }
    pub fn empty_predecessor(
        &self,
        section: usize,
        outsecs: &[OutputSection],
        previous: Option<usize>,
    ) -> Option<usize> {
        use bald_elf_types::{SHF_EXECINSTR, SHF_WRITE};
        let flags = outsecs[section].flags & (SHF_WRITE | SHF_EXECINSTR);
        previous.filter(|&index| outsecs[index].flags & (SHF_WRITE | SHF_EXECINSTR) == flags)
    }
    pub fn resume_empty_output(&self, output: &OutputSection, plan: Option<&ScriptSecPlan>) -> bool {
        !self.lld
            && output.size == 0
            && bald_layout_script_types::output_description(self.layout.sections, output)
                .is_none_or(|o| o.addr.is_none())
            && !self.retained_empty_output(output)
            && plan.is_some_and(|p| {
                p.items.iter().all(|item| item.assignment_only_or_absent(self.linker_made))
                    || p.items.iter().all(bald_layout_script_types::ScriptItem::input_like)
            })
    }
    pub fn resumes_empty_next(&self, assignments: bool, output: &bald_script_sections::OutputSection) -> bool {
        bald_layout_script_empty::resumes_next(self.lld, assignments, output)
            && !(self.layout.sections.insert().is_some()
                && !self.lld
                && assignments
                && output.addr.is_some()
                && !output.has_fixed_addr())
    }
    /// Removed addressed descriptions affect sizing but not following assignments.
    #[inline]
    fn ignored_empty_address(&self, output: &OutputSection) -> bool {
        !self.lld
            && output.size == 0
            && bald_layout_script_types::output_description(self.layout.sections, output)
                .is_some_and(|description| description.addr.is_some() && !self.body_symbols(description))
    }
    /// An absent backend input cannot consume a removed description's two cursors.
    #[inline]
    pub fn removed_cursor(
        &self,
        output: &OutputSection,
        (stripped, before, ignored): (bool, u64, Option<u64>),
        prior: (u64, Option<u64>, Option<u64>),
        current: (u64, Option<u64>, Option<u64>),
    ) -> (u64, Option<u64>, Option<u64>) {
        if (prior.1.is_some() || prior.2.is_some()) && self.empty_backend_orphan(output) {
            prior
        } else if stripped && self.ignored_empty_address(output) {
            // The next section resumes where a removed predecessor began;
            // assignments still see the counter that one left.
            (current.0, ignored.or(Some(prior.0)), ignored.or(Some(before)))
        } else {
            current
        }
    }
    /// GNU ld ignores a stripped, symbol-free section after a removed one: it
    /// neither resumes nor moves the counter the removed one set.
    pub fn ignored_after_removed(&self, output: &OutputSection, stripped: bool, resuming: bool) -> bool {
        !self.lld
            && stripped
            && resuming
            && output.size == 0
            && bald_layout_script_types::output_description(self.layout.sections, output)
                .is_some_and(|description| description.addr.is_none() && !self.body_symbols(description))
    }
    fn retained_empty_output(&self, output: &OutputSection) -> bool {
        output.size == 0
            && self.lld
            && output.script_index().is_some_and(|command| self.empty_retention.keeps(self.layout.sections, command))
    }
    /// Whether BFD ignores `output`, for holding only empty inputs and assigning
    /// nothing: `.` stays where it was before it.
    pub fn ignored(
        &self,
        (id, output): (usize, &OutputSection),
        description: Option<&bald_script_sections::OutputSection>,
    ) -> bool {
        self.stripped_output(id, output) && !description.is_some_and(|d| self.body_symbols(d))
    }
    pub fn stripped_output(&self, section: usize, output: &OutputSection) -> bool {
        if self.relocatable
            || self.retained_empty_output(output)
            || self.lld
                && output.size == 0
                && bald_layout_script_types::output_description(self.layout.sections, output)
                    .is_some_and(|description| description.overlay_lead)
        {
            return false;
        }
        self.stripped_empty_section(section, output)
            || output.size == 0
                && bald_layout_script_types::output_description(self.layout.sections, output).is_none_or(
                    |description| {
                        description
                            .body
                            .iter()
                            .all(|c| matches!(c, bald_script_sections::SecCommand::Input(spec) if !spec.keep))
                    },
                )
    }
    /// Empty inputs lose their headers unless KEEP (or, as in LLD, any input) retains them.
    pub fn stripped_empty_section(&self, section: usize, output: &OutputSection) -> bool {
        self.can_strip_empty(output) && self.stripped_empty_plan(section, output, self.plan(section))
    }
    fn can_strip_empty(&self, output: &OutputSection) -> bool {
        !(self.relocatable
            || output.size != 0
            || self.lld
                && (output.inputs.any()
                    || output
                        .script_index()
                        .is_some_and(|command| self.empty_retention.keeps(self.layout.sections, command))))
    }
    fn stripped_empty_plan(&self, section: usize, output: &OutputSection, plan: Option<&ScriptSecPlan>) -> bool {
        let Some(plan) = plan else {
            // An orphan: ld drops it, empty, without moving `.` for its alignment.
            let made = |input: &LinkerMade| input.id.is_some_and(|id| id.index() == section);
            return self.assign_addresses && !self.linker_made.iter().any(made);
        };
        if plan.kept_inputs() {
            return false;
        }
        let Some(description) = bald_layout_script_types::output_description(self.layout.sections, output) else {
            return false;
        };
        if self.lld && description.overlay_lead {
            return false;
        }
        if description.body.iter().any(
            |item| matches!(item, bald_script_sections::SecCommand::Assign(a) if a.is_dot_marker() || self.lld && !a.provide),
        ) {
            return false;
        }
        // Without KEEP no generated input can retain this empty description.
        if !description
            .body
            .iter()
            .any(|item| matches!(item, bald_script_sections::SecCommand::Input(spec) if spec.keep))
        {
            return true;
        }
        !self.linker_made.iter().any(|input| {
            let Some(bald_script_sections::Place::Into { rank, .. }) = self.layout.sections.place(self.layout.sections.linker_file(), input.name, input.flags) else { return false; };
            description.body.iter().any(|command| matches!(command, bald_script_sections::SecCommand::Input(spec) if spec.keep && spec.rank == rank))
        })
    }
}
impl PassInputs<'_> {
    /// Whether the first pass has no value yet for a symbol in `expression`.
    pub fn reads_later(&self, expression: &bald_script_expr::Expr, values: &FxHashMap<Vec<u8>, u64>) -> bool {
        let mut names = Vec::new();
        if self.previous_symbols.is_none() {
            expression.value_refs(&mut names);
        }
        names.iter().any(|&name| !values.contains_key(name))
    }
    pub fn gnu_relro_adjusted(&self) -> bool {
        !self.lld && matches!(self.previous_relro_len, Some(bald_script_relro_types::RelroAdjustment::Start(..)))
    }
}
