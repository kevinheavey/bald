use anyhow::{Context, Result};
use bald_elf_abi::Sym;
use bald_elf_ppc64::plt_notoc_shift;
use bald_elf_types::{
    Arch, SHF_ALLOC, SHF_TLS, SHN_ABS, SHN_LORESERVE, SHN_UNDEF, STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC,
    STT_GNU_IFUNC, STT_NOTYPE, STT_TLS, plain_binding,
};
use bald_got_key::GotTarget;
use bald_input_types::{FileId, FileRef, GlobalId, InputSectionId, InputSymbolId, SectionId, SymbolValue};
use bald_iplt_table::{IpltSlotId, IpltTable};
use bald_layout_assign_state::{PreparedLayout, PreparedSymbols};
use bald_layout_assign_symbols::prep::{GlobalPrep, missing_section};
use bald_layout_assign_symbols::{PrefetchStage, section_sym_value};
use bald_layout_linker_names::LinkerNames;
use bald_layout_placement::{DROPPED, Deletions, EH_FRAME_SEC, MERGE_SEC, Placement, symbol_section};
use bald_layout_symbol_range::{array_lookup_name, gnu_missing_array_owner};
use bald_layout_types::CopyRelocation;
use bald_parallel_write::prefetch_read;
use bald_resolve_defsym::check_undefined_alias_target;
use bald_resolve_types::{
    Definition, Global, LostCopy, Resolution, StrongReference, TLS_COMMON, start_stop_section_name,
};
use bald_script_env::SectionRef;
use bald_script_expr::eval::SymbolSection;
use rustc_hash::{FxHashMap, FxHashSet};
#[derive(Clone, Copy)]
pub struct GlobalOut<'link> {
    pub symbol: Sym,
    pub name: &'link [u8],
    pub origin: Option<InputSymbolId>,
}
const _: [(); std::mem::size_of::<(Sym, &'static [u8], Option<InputSymbolId>)>()] =
    [(); std::mem::size_of::<GlobalOut<'static>>()];
#[derive(Clone, Copy)]
pub struct FastGlobalOut<'link> {
    pub symbol: Sym,
    pub name: &'link [u8],
}
const _: [(); std::mem::size_of::<(Sym, &'static [u8])>()] = [(); std::mem::size_of::<FastGlobalOut<'static>>()];
pub enum GlobalRecords<'link> {
    General(Vec<Option<GlobalOut<'link>>>),
    Fast(Vec<Option<FastGlobalOut<'link>>>),
}
pub struct GlobalResolveContext<'a, 'link> {
    files: &'a [FileRef<'link>],
    layout: &'a PreparedLayout<'link>,
    symbols: &'a PreparedSymbols,
    prep: &'a GlobalPrep,
    gnu_unique: bool,
    deletions: &'a Deletions,
    by_addr: Vec<(u64, u64, u32)>,
    absolute_syms: FxHashSet<Vec<u8>>,
    rejected: &'a rustc_hash::FxHashMap<GlobalId, bald_resolve_types::RejectedSymbol>,
    script_locals: &'a FxHashSet<GlobalId>,
    shared: bool,
    lld: bool,
    gc_sections: bool,
    gnu_arrays: bool,
    relocation_needed: &'a [bool],
    linker_aliases: &'a [(&'a [u8], &'a [u8])],
    start_stop_renamed: &'a [(&'a [u8], &'a [u8])],
    alias_targets: FxHashMap<&'a [u8], (u64, u8)>,
    /// Where each alias chain ends: at a script symbol, for a value, or at
    /// an alias target, for a type.
    value_ends: FxHashMap<&'a [u8], &'a [u8]>,
    type_ends: FxHashMap<&'a [u8], &'a [u8]>,
    headers: bald_elf_reserved_symbols::headers::Policy,
    script_metadata: Option<Box<FxHashMap<GlobalId, (u8, u64)>>>,
    script_thumb: Option<Box<FxHashSet<GlobalId>>>,
    inactive_provides: Option<Box<FxHashSet<GlobalId>>>,
}
#[derive(Clone)]
pub struct GlobalResolvePolicy<'a> {
    pub headers: bald_elf_reserved_symbols::headers::Policy,
    pub script_metadata: Option<Box<FxHashMap<GlobalId, (u8, u64)>>>,
    pub rejected: &'a rustc_hash::FxHashMap<GlobalId, bald_resolve_types::RejectedSymbol>,
    pub script_locals: &'a FxHashSet<GlobalId>,
    pub shared: bool,
    pub lld: bool,
    pub gc_sections: bool,
    pub headerless: bool,
    pub relocation_needed: &'a [bool],
    pub script: Option<&'a bald_script_sections::Sections>,
    pub gnu_unique: bool,
    pub linker_aliases: &'a [(&'a [u8], &'a [u8])],
    pub start_stop_renamed: &'a [(&'a [u8], &'a [u8])],
}
/// The section of a definition and its place, if the file has a place for it.
#[inline(always)]
fn placed_section<'p>(
    object: &FileRef<'_>,
    reference: InputSymbolId,
    placements: &'p [Placement],
) -> Option<(SectionId, &'p Placement)> {
    let index = object.sym_real_section(reference.sym.index())?;
    let placement = placements.get(index.index())?;
    Some((index, placement))
}
/// The section of a definition in `.eh_frame`, whose places can change.
#[inline(always)]
fn unwind_section(placed: Option<(SectionId, &Placement)>) -> Option<SectionId> {
    let (section, placement) = placed?;
    if placement.out_sec == EH_FRAME_SEC { Some(section) } else { None }
}
/// The slot of the stub that stands for an IFUNC.
#[inline(always)]
fn ifunc_slot(iplt: &IpltTable, symbol: &Sym, target: GotTarget) -> Option<IpltSlotId> {
    if symbol.sym_type() != STT_GNU_IFUNC {
        return None;
    }
    iplt.slots.get(&target).copied()
}
impl<'a, 'link> GlobalResolveContext<'a, 'link> {
    pub fn new(
        files: &'a [FileRef<'link>],
        layout: &'a PreparedLayout<'link>,
        symbols: &'a PreparedSymbols,
        prep: &'a GlobalPrep,
        policy: GlobalResolvePolicy<'a>,
        deletions: &'a Deletions,
        resolution: &Resolution<'link>,
    ) -> Self {
        let mut by_addr: Vec<(u64, u64, u32)> = layout
            .sections
            .order
            .iter()
            .map(|section| &layout.sections.outsecs[*section])
            .zip(layout.sections.order.iter())
            .filter(|(o, _)| o.flags & SHF_ALLOC != 0 && o.flags & SHF_TLS == 0)
            .filter(|_| !prep.sec_shndx.is_empty())
            .map(|(o, section)| (o.addr, o.addr.saturating_add(o.size), prep.sec_shndx[section.index()]))
            .collect();
        by_addr.sort_unstable();
        let absolute_syms = policy
            .script
            .filter(|_| !symbols.script_syms.is_empty())
            .map(|script| {
                script
                    .absolute_symbols()
                    .into_iter()
                    .filter(|name| symbols.script_syms.contains_key(*name))
                    .map(|name| name.to_vec())
                    .collect()
            })
            .unwrap_or_default();
        Self {
            inactive_provides: (!policy.lld).then(|| bald_resolve_defsym::provides::inactive(resolution)).flatten(),
            script_thumb: (!policy.lld && prep.arch.is_arm() && !resolution.script_symbols.is_empty())
                .then(|| Box::new(bald_layout_symbol_range::thumb_aliases(files, resolution))),
            headers: policy.headers,
            script_metadata: policy.script_metadata,
            rejected: policy.rejected,
            script_locals: policy.script_locals,
            shared: policy.shared,
            lld: policy.lld,
            gc_sections: policy.gc_sections,
            gnu_arrays: !policy.lld && policy.script.is_none_or(|script| script.only_assigns_after_default()),
            relocation_needed: policy.relocation_needed,
            linker_aliases: policy.linker_aliases,
            start_stop_renamed: policy.start_stop_renamed,
            alias_targets: FxHashMap::default(),
            value_ends: FxHashMap::default(),
            type_ends: FxHashMap::default(),
            files,
            layout,
            symbols,
            prep,
            gnu_unique: policy.gnu_unique,
            deletions,
            by_addr,
            absolute_syms,
        }
    }
    pub fn settle_alias_targets(
        &mut self,
        resolution: &Resolution<'link>,
        bulk: Option<&[CopyRelocation]>,
    ) -> Result<()> {
        self.value_ends = bald_layout_symbol_range::alias_ends(self.linker_aliases, |name| {
            self.symbols.script_syms.contains_key(name)
        });
        for &(_, target) in self.linker_aliases {
            let Some(index) = resolution.lookup_idx(target) else {
                continue;
            };
            let global = &resolution.globals[index.index()];
            check_undefined_alias_target(self.files, resolution, index, self.lld)?;
            let sym_type = match global.def {
                Definition::LinkerDefined => continue,
                Definition::Common { .. } | Definition::DiscardedCommon { .. } => global.common_type(self.lld),
                Definition::Dynamic { sym_type, .. } => sym_type,
                Definition::Section(r) => self.files[r.file.index()].symbols[r.sym.index()].sym_type(),
                Definition::Absolute { .. } | Definition::WeakUndef | Definition::DeferredUndef => STT_NOTYPE,
            };
            let (mut copy, mut copy_value) = (*global, resolution.values.get(index));
            self.resolve_general(index.index(), (&mut copy, &mut copy_value))?;
            let dynamic = self.layout.dyn_info.as_ref();
            if !self.lld
                && matches!(global.def, Definition::Dynamic { .. })
                && let Some(address) = dynamic.and_then(|d| d.plt_addr(&self.layout.sections.outsecs, index))
            {
                copy_value = SymbolValue::resolved(address);
            }
            if let (Definition::Dynamic { .. }, Some(bulk), Some(d)) = (global.def, bulk, self.layout.dyn_info.as_ref())
                && d.plt_addr(&self.layout.sections.outsecs, index).is_none()
                && let Some(slot) = bulk.iter().find(|c| c.global == index)
            {
                copy_value = SymbolValue::resolved(slot.address);
            }
            if let Definition::Dynamic { weak, source, .. } = global.def
                && !self.layout.dyn_info.as_ref().is_some_and(|d| {
                    (bulk.unwrap_or(&d.metadata.copies).iter()).any(|c| c.global == index)
                        || d.link_storage(index, weak && (self.lld || source.dso().is_none()), |_| None, |_| None)
                            .is_some()
                })
            {
                anyhow::bail!("--defsym target `{}` has no link-time address", String::from_utf8_lossy(target));
            }
            (self.alias_targets).insert(target, (copy_value.resolved_value(), sym_type));
        }
        if !self.alias_targets.is_empty() {
            self.type_ends =
                bald_layout_symbol_range::alias_ends(self.linker_aliases, |name| self.alias_targets.contains_key(name));
        }
        Ok(())
    }
    fn alias_type(&self, name: &[u8]) -> u8 {
        let end = self.type_ends.get(name).copied().unwrap_or(name);
        self.alias_targets.get(end).map_or(STT_NOTYPE, |&(_, sym_type)| sym_type)
    }
    fn linker_value(&self, mut name: &'a [u8]) -> Result<u64> {
        if let Some(at) = name.iter().position(|&byte| byte == b'@') {
            if let Some(&value) = self.symbols.script_syms.get(name) {
                return Ok(value);
            }
            name = &name[..at];
        }
        name = self.value_ends.get(name).copied().unwrap_or(name);
        if let Some(&value) = self.symbols.script_syms.get(name) {
            anyhow::ensure!(
                !(self.lld && name == b"_GLOBAL_OFFSET_TABLE_"),
                "cannot redefine linker defined symbol '_GLOBAL_OFFSET_TABLE_'"
            );
            return Ok(value);
        }
        if let Some(&(value, _)) = self.alias_targets.get(name) {
            return Ok(value);
        }
        LinkerNames {
            layout: self.layout,
            symbols: self.symbols,
            prep: self.prep,
            header: self.headers.address,
            start_stop_renamed: self.start_stop_renamed,
            shared: self.shared,
            lld: self.lld,
            gnu_arrays: self.gnu_arrays,
        }
        .value(name)
    }
    pub fn script_ifunc_resolver(&self, name: &[u8]) -> Option<u64> {
        (!self.lld && (self.prep.arch.is_aarch64() || self.prep.arch.is_riscv() || self.prep.arch.is_x86_family()))
            .then(|| self.symbols.script_syms.get(name).copied())
            .flatten()
    }
    pub fn tls_vaddr(&self) -> u64 {
        self.prep.tls_vaddr
    }
    pub fn lld(&self) -> bool {
        self.prep.lld
    }
    pub fn layout(&self) -> &'a PreparedLayout<'link> {
        self.layout
    }
    /// Whether undefined symbols can count on `.dynsym`: a GNU script may discard it.
    fn has_dynsym(&self, info: &bald_layout_types::DynInfo) -> bool {
        self.lld
            || self.prep.emit_relocs
            || self.layout.sections.outsecs[info.layout.dynsym_sec].sh_type == bald_elf_types::SHT_DYNSYM
    }
    fn unused_discarded_copy(&self, index: usize, global: &Global<'_>) -> bool {
        let ordinary = matches!(global.strong_ref(), None | Some(StrongReference::File(_)));
        (self.gc_sections || !self.lld && global.lost_copy == LostCopy::Strong)
            && (ordinary || self.gc_sections && self.lld)
            && self.relocation_needed.get(index).copied() != Some(true)
    }
    pub fn section_of_value(&self, value: u64) -> Option<u32> {
        bald_layout_symbol_range::section_of_value(&self.by_addr, value)
    }
    fn script_symbol_shndx(&self, name: &[u8], value: u64) -> (u16, u32) {
        if self.lld
            && !self.symbols.script_syms.contains_key(name)
            && let Some(index) = bald_layout_symbol_range::lld_end_section(
                name,
                &self.layout.sections.outsecs,
                &self.layout.sections.order,
                &self.prep.sec_shndx,
            )
        {
            return symbol_section(index);
        }
        let by_value = || {
            self.prep
                .empty_bound_section(name, value)
                .or_else(|| {
                    let s = &self.layout.sections;
                    gnu_missing_array_owner(self.gnu_arrays, (name, value), &s.outsecs, &s.order, &self.prep.sec_shndx)
                })
                .filter(|_| !self.symbols.script_syms.contains_key(name))
                .or_else(|| {
                    self.section_of_value(bald_layout_symbol_range::lookup_address(
                        array_lookup_name(name, &self.layout.sections.outsecs),
                        value,
                        self.prep.image_end,
                        self.prep.arch,
                        self.prep.gnu_end,
                        !self.symbols.script_syms.contains_key(name),
                    ))
                })
                .or_else(|| {
                    // With only COMMON/BSS storage, the byte before _edata
                    // lies in a page gap; GNU attributes the boundary to BSS.
                    if !self.lld && matches!(name, b"_edata" | b"edata") && !self.symbols.script_syms.contains_key(name)
                    {
                        self.section_of_value(value)
                    } else {
                        None
                    }
                })
                .map_or((SHN_ABS, 0), symbol_section)
        };
        match self.symbols.script_sym_sections.get(name) {
            Some(
                SymbolSection::Section(SectionRef::Undefined)
                | SymbolSection::Input(SectionRef::Undefined)
                | SymbolSection::BodyDot(SectionRef::Undefined),
            ) => (SHN_UNDEF, 0),
            Some(SymbolSection::Absolute) => (SHN_ABS, 0),
            Some(
                SymbolSection::Section(section)
                | SymbolSection::Input(section)
                | SymbolSection::BodyDot(section)
                | SymbolSection::DotIn(section),
            ) => bald_layout_symbol_range::section_index(section, &self.symbols.by_name)
                .and_then(|index| self.prep.sec_shndx.get(index).copied())
                .filter(|&shndx| shndx != 0)
                .map_or_else(by_value, symbol_section),
            Some(SymbolSection::Dot) => by_value(),
            None if self.absolute_syms.contains(name) => (SHN_ABS, 0),
            None => by_value(),
        }
    }
    #[inline(always)]
    pub fn prefetch(&self, global: &Global<'link>, stage: PrefetchStage) {
        let Definition::Section(reference) = global.def else {
            return;
        };
        let Some(object) = self.files.get(reference.file.index()) else {
            return;
        };
        if stage == PrefetchStage::Object {
            prefetch_read(&object.symbols);
            if let Some(placements) = self.layout.sections.placements.get(reference.file.index()) {
                prefetch_read(placements);
            }
            return;
        }
        let Some(symbol) = object.symbols.get(reference.sym.index()) else {
            return;
        };
        match stage {
            PrefetchStage::Object | PrefetchStage::Symbol => prefetch_read(symbol),
            PrefetchStage::Placement => {
                if let Some(placement) =
                    self.layout.sections.placements[reference.file.index()].get(usize::from(symbol.st_shndx))
                {
                    prefetch_read(placement);
                }
            }
        }
    }
    /// The `.symtab` row of a definition in an input file. `stub` is the
    /// address of an IFUNC's canonical stub.
    #[inline(always)]
    fn section_record(
        &self,
        global: &Global<'link>,
        reference: InputSymbolId,
        (object, symbol, placed): (&FileRef<'link>, &Sym, Option<(SectionId, &Placement)>),
        value: u64,
        stub: Option<SymbolValue>,
    ) -> Result<Option<GlobalOut<'link>>> {
        let (shndx, index) = if stub.is_some() {
            self.prep.ifunc_section(self.layout.synthetic.ifunc_sections)?
        } else if symbol.is_abs() {
            (SHN_ABS, 0)
        } else {
            let Some((_, placement)) = placed else {
                return Err(missing_section(global.name()));
            };
            if placement.out_sec == DROPPED {
                return Ok(None);
            }
            symbol_section(if placement.out_sec == MERGE_SEC {
                let fragment = &self.layout.sections.merge[placement.merge_map().index()];
                self.prep.sec_shndx[fragment.outsec.index()]
            } else if placement.out_sec == EH_FRAME_SEC {
                self.prep.sec_shndx
                    [self.layout.synthetic.eh_sec.context("unwind symbol has no output section")?.index()]
            } else {
                self.prep.sec_shndx[placement.out_sec.output_index()]
            })
        };
        Ok(Some(GlobalOut {
            symbol: Sym {
                st_name: index,
                st_info: global.defined_info(if stub.is_some() {
                    (symbol.st_info & 0xf0) | STT_FUNC
                } else {
                    plain_binding(symbol.st_info, self.gnu_unique)
                }),
                st_other: global.visibility()
                    | (u8::from(global.variant_cc) << 7)
                    | (symbol.st_other & self.prep.other_mask),
                st_shndx: shndx,
                st_value: match symbol.sym_type() {
                    STT_TLS => self.prep.tls_offset(symbol, value, object.name)?,
                    _ => stub.map_or(value, SymbolValue::resolved_value),
                },
                st_size: placed.map_or(symbol.st_size, |(section, _)| {
                    self.deletions.remap_size(
                        InputSectionId::new(reference.file, section),
                        symbol.st_value,
                        symbol.st_size,
                    )
                }),
            },
            name: global.name(),
            origin: Some(reference),
        }))
    }
    /// The `.symtab` row of a COMMON symbol at `value`.
    #[inline(always)]
    fn common_record(&self, global: &Global<'link>, value: u64, size: u64) -> GlobalOut<'link> {
        GlobalOut {
            symbol: Sym {
                st_name: if global.tls & TLS_COMMON != 0 {
                    self.prep.tls_common_shndx.1
                } else {
                    self.prep.common_shndx.1
                },
                st_info: (STB_GLOBAL << 4) | global.common_type(self.lld),
                st_other: global.visibility() | (u8::from(global.variant_cc) << 7),
                st_shndx: if global.tls & TLS_COMMON != 0 {
                    self.prep.tls_common_shndx.0
                } else {
                    self.prep.common_shndx.0
                },
                st_value: value.wrapping_sub(if global.tls & TLS_COMMON != 0 { self.prep.tls_vaddr } else { 0 }),
                st_size: size,
            },
            name: global.name(),
            origin: None,
        }
    }
    /// The `.symtab` row of an absolute symbol.
    #[inline(always)]
    fn absolute_record(&self, global: &Global<'link>, value: u64, size: u64, sym_type: u8) -> GlobalOut<'link> {
        GlobalOut {
            symbol: Sym {
                st_name: 0,
                st_info: (STB_GLOBAL << 4) | sym_type,
                st_other: global.visibility() | (u8::from(global.variant_cc) << 7),
                st_shndx: SHN_ABS,
                st_value: if self.prep.arch == Arch::X32 { u64::from(value as u32) } else { value },
                st_size: size,
            },
            name: global.name(),
            origin: None,
        }
    }
    /// The `.symtab` row of a weak name without a definition, if it gets one.
    fn weak_record(&self, global: &Global<'link>, global_index: usize) -> Option<GlobalOut<'link>> {
        let id = GlobalId::from_usize_unchecked(global_index);
        // GNU ld lists one only when an output .dynsym imports it.
        let dynamic = self.layout.dyn_info.as_ref().filter(|info| self.has_dynsym(info));
        let imported = dynamic.is_some_and(|info| info.metadata.dynsym_map.get(id).is_some());
        // TLS-use bits record ordinary declarations too; a pure -u
        // root has neither that input provenance nor a lost copy.
        if (!self.lld && global.strong_ref().is_none() && !imported && !self.prep.emit_relocs)
            || (!self.lld
                && global.strong_ref().is_some()
                && (global.strong_ref() != Some(StrongReference::Forced)
                    || self.layout.dyn_info.is_none() && (global.tls != 0 || global.lost_copy != LostCopy::None))
                && !self.prep.emit_relocs
                && self.relocation_needed.get(global_index) != Some(&true))
            || self.unused_discarded_copy(global_index, global)
        {
            return None;
        }
        let binding = if self.lld || self.prep.emit_relocs || global.strong_ref() == Some(StrongReference::Forced) {
            global.unresolved_binding()
        } else {
            STB_WEAK
        };
        let symbol_type = if global.lost_copy == LostCopy::None { STT_NOTYPE } else { global.unresolved_type() };
        Some(GlobalOut {
            symbol: Sym {
                st_name: 0,
                st_info: plain_binding((binding << 4) | symbol_type, self.gnu_unique),
                st_other: global.visibility() | (u8::from(global.variant_cc) << 7),
                st_shndx: SHN_UNDEF,
                st_value: 0,
                st_size: 0,
            },
            name: global.name(),
            origin: None,
        })
    }
    /// The `.symtab` row of a name whose references relaxation should have consumed.
    fn deferred_record(&self, global: &Global<'link>, global_index: usize) -> Option<GlobalOut<'link>> {
        // Relaxation consumed every reference (a survivor fails the
        // link), so nothing names it (GNU ld PR 4317), unless kept
        // relocations or `-u` do.
        if self.unused_discarded_copy(global_index, global)
            || !self.prep.emit_relocs && global.strong_ref() != Some(StrongReference::Forced)
        {
            return None;
        }
        Some(GlobalOut {
            symbol: Sym {
                st_name: 0,
                st_info: (STB_GLOBAL << 4) | STT_NOTYPE,
                st_other: global.visibility() | (u8::from(global.variant_cc) << 7),
                st_shndx: SHN_UNDEF,
                st_value: 0,
                st_size: 0,
            },
            name: global.name(),
            origin: None,
        })
    }
    /// The `.symtab` row of a symbol from a shared object, if it gets one.
    fn dynamic_record(
        &self,
        global: &Global<'link>,
        global_index: usize,
        assigned: SymbolValue,
        (mut sym_type, mut size): (u8, u64),
        (copied, canonical, weak): (bool, bool, bool),
    ) -> Option<GlobalOut<'link>> {
        let mut st_other = 0;
        if let Some(dynamic) = &self.layout.dyn_info {
            let global_id = GlobalId::from_usize_unchecked(global_index);
            let listed = (!self.lld && global.strong_ref() == Some(StrongReference::Forced))
                || self.has_dynsym(dynamic)
                    && (dynamic.metadata.dynsym_map.get(global_id).is_some()
                        || self.relocation_needed.get(global_index).copied() == Some(true));
            if !listed {
                return None;
            }
            if !dynamic.metadata.dynsym_undef_overrides.is_empty()
                && let Some(&(t, s)) = dynamic.metadata.dynsym_undef_overrides.get(&global_id)
            {
                (sym_type, size) = (t as u8, s);
                if matches!(self.prep.arch, Arch::Ppc64 | Arch::Ppc64Be) {
                    st_other = (t >> 8) as u8 & 0xe0;
                }
            }
        }
        let value = assigned.resolved_value();
        let (st_shndx, st_name, st_value, st_size) = match copied.then(|| self.section_of_value(value)).flatten() {
            Some(shndx) => {
                let (shndx, index) = symbol_section(shndx);
                (shndx, index, value, size)
            }
            None if canonical => (SHN_UNDEF, 0, value, 0),
            None => (SHN_UNDEF, 0, 0, 0),
        };
        Some(GlobalOut {
            symbol: Sym {
                st_name,
                st_info: (if global.lost_copy == LostCopy::Unique && self.gnu_unique {
                    bald_elf_types::STB_GNU_UNIQUE
                } else if weak {
                    STB_WEAK
                } else {
                    STB_GLOBAL
                } << 4)
                    | if sym_type == STT_GNU_IFUNC && st_shndx == SHN_UNDEF { STT_FUNC } else { sym_type },
                st_other,
                st_shndx,
                st_value,
                st_size,
            },
            name: global.name(),
            origin: None,
        })
    }
    /// The `.symtab` row of a name that the linker defines as `value`, before a
    /// 32-bit target cuts it short. `stub` says that an IFUNC stub gives it.
    fn linker_record(
        &self,
        global: &Global<'link>,
        global_index: usize,
        value: u64,
        stub: bool,
    ) -> Option<GlobalOut<'link>> {
        let outsecs = &self.layout.sections.outsecs;
        let id = GlobalId::from_usize_unchecked(global_index);
        let ehdr = self.headers.auto(global.name());
        let toc = global.name() == b".TOC."
            && self.files.first().is_some_and(|file| file.e_machine == bald_elf_types::EM_PPC64);
        let explicit = self.symbols.script_syms.contains_key(global.name());
        let script_hidden = explicit && self.script_locals.contains(&id);
        let anchor = bald_layout_symbol_range::anchor_metadata(global.name(), self.lld, explicit);
        let original = self.rejected.get(&id);
        let header = ehdr
            || !explicit
                // (Asked first, as few names have that address, and the last question reads every alias.)
                && value == self.headers.address.unwrap_or(self.layout.image.base)
                && (bald_layout_symbol_range::header_anchor(global.name(), self.lld, &self.symbols.by_name)
                    || bald_layout_symbol_range::header_alias(self.linker_aliases, self.lld, global.name()));
        let (shndx, index) = if header || (!self.lld && global.name() == b"_TLS_MODULE_BASE_") {
            self.layout
                .sections
                .order
                .iter()
                .find(|s| outsecs[**s].flags & if header { SHF_ALLOC } else { SHF_TLS } != 0)
                .map(|s| symbol_section(self.prep.sec_shndx.get(s.index()).copied().unwrap_or(0)))
                .unwrap_or((SHN_ABS, 0))
        } else if global.name() == b"__GNU_EH_FRAME_HDR" && !explicit {
            self.layout
                .synthetic
                .eh_hdr_sec
                .and_then(|section| self.prep.sec_shndx.get(section.index()).copied())
                .map_or((SHN_ABS, 0), symbol_section)
        } else if self.lld && global.name() == b"__global_pointer$" && !explicit {
            self.symbols
                .by_name
                .get(b".sdata".as_slice())
                .and_then(|section| self.prep.sec_shndx.get(section.index()).copied())
                .filter(|&index| index != 0)
                .map_or((1, 0), symbol_section)
        } else if self.lld && global.name() == b"__bss_start" && !explicit {
            self.symbols
                .by_name
                .get(self.prep.bss_section(&self.symbols.by_name))
                .and_then(|section| self.prep.sec_shndx.get(section.index()).copied())
                .filter(|&index| index != 0)
                .or_else(|| self.prep.empty_bound_section(global.name(), value))
                .map_or((SHN_ABS, 0), symbol_section)
        } else if global.name() == b"_PROCEDURE_LINKAGE_TABLE_"
            && !explicit
            && !self.symbols.by_name.contains_key(b".plt".as_slice())
        {
            // As in GNU ld. An object's name in `.text` would make the code look like data.
            (SHN_ABS, 0)
        } else if toc && !explicit {
            outsecs
                .iter()
                .position(|s| &*s.name == b".got")
                .map(|i| symbol_section(self.prep.sec_shndx.get(i).copied().unwrap_or(0)))
                .unwrap_or((SHN_ABS, 0))
        } else if stub {
            self.section_of_value(value).map_or((SHN_ABS, 0), symbol_section)
        } else if let Some(suffix) = bald_layout_symbol_range::bound_suffix(global.name()).filter(|_| !explicit) {
            self.symbols
                .by_name
                .get(start_stop_section_name(self.start_stop_renamed, suffix))
                .and_then(|id| self.prep.sec_shndx.get(id.index()).copied())
                .map_or((SHN_ABS, 0), symbol_section)
        } else {
            self.script_symbol_shndx(global.name(), value)
        };
        let value = if self.prep.arch.is_32bit() { u64::from(value as u32) } else { value };
        let gnu_local =
            !(self.lld || explicit || original.is_some()) && bald_elf_reserved_symbols::local_symbol(global.name());
        let emit = shndx != SHN_UNDEF
            || original.is_some_and(|o| {
                (!o.hidden && o.original.is_some() && self.shared)
                    || self.relocation_needed.get(global_index).copied().unwrap_or(false)
            });
        if !emit {
            return None;
        }
        let metadata = self.script_metadata.as_deref().and_then(|values| values.get(&id));
        Some(GlobalOut {
            symbol: Sym {
                st_name: index,
                st_info: (original.map_or(
                    if script_hidden
                        || global.name() == b"_TLS_MODULE_BASE_"
                        || toc
                        || ehdr
                        || gnu_local
                        || anchor.is_some()
                    {
                        STB_LOCAL
                    } else {
                        STB_GLOBAL
                    },
                    |o| {
                        bald_script_rejected::binding(
                            o,
                            self.files,
                            global.strong_reference().is_some() || shndx != SHN_UNDEF,
                        )
                    },
                ) << 4)
                    | if let Some(&(kind, _)) = metadata {
                        kind
                    } else if let Some((kind, _)) = anchor {
                        kind
                    } else if global.name() == b"_TLS_MODULE_BASE_" {
                        STT_TLS
                    } else if self.alias_targets.is_empty() {
                        STT_NOTYPE
                    } else {
                        self.alias_type(global.name())
                    },
                st_other: if let Some((_, visibility)) = anchor {
                    visibility
                } else if ehdr && self.lld {
                    2
                } else if original.is_some_and(|o| o.hidden) || script_hidden || gnu_local {
                    0
                } else {
                    global.visibility()
                },
                st_shndx: shndx,
                st_value: value.wrapping_sub(if global.name() == b"_TLS_MODULE_BASE_" {
                    self.prep.tls_vaddr
                } else {
                    0
                }),
                st_size: metadata.map_or(0, |&(_, size)| size),
            },
            name: global.name(),
            origin: None,
        })
    }
    /// The address of an IFUNC is that of its stub, if it has one.
    #[inline(always)]
    fn callable_value(&self, symbol: &Sym, target: GotTarget, value: u64) -> SymbolValue {
        let synthetic = &self.layout.synthetic;
        SymbolValue::resolved(match ifunc_slot(&synthetic.iplt, symbol, target) {
            Some(slot) => self.prep.ifunc_address(slot, synthetic.iplt_addr, synthetic.igot_addr),
            None => value,
        })
    }
    /// The address in this image that stands for a symbol of a shared object, whether it is that of a
    /// copy or of a canonical PLT entry, and whether the symbol stays weak.
    fn dynamic_value(&self, global_id: GlobalId, mut weak: bool) -> (SymbolValue, (bool, bool, bool)) {
        let mut value = SymbolValue::ZERO;
        let (mut copied, mut canonical) = (false, false);
        if let Some(dynamic) = &self.layout.dyn_info {
            if let Some(address) = dynamic.plt_addr(&self.layout.sections.outsecs, global_id) {
                canonical = !dynamic.metadata.shared && dynamic.metadata.canonical_plts.contains(&global_id);
                if canonical
                    || (!self.lld
                        && !dynamic.metadata.shared
                        && (dynamic.metadata.arch == Arch::X86_64
                            || (dynamic.metadata.arch == Arch::X86 || dynamic.metadata.arch.is_aarch64())
                                && dynamic.layout.dt_flags_1 & bald_elf_types::DF_1_PIE == 0))
                {
                    let address = if canonical && matches!(dynamic.metadata.arch, Arch::Ppc64 | Arch::Ppc64Be) {
                        address + plt_notoc_shift(dynamic.metadata.plt_syms.len() as u64)
                    } else {
                        address
                    };
                    value = SymbolValue::resolved(address);
                }
            } else if let Some(copy) = dynamic.metadata.copies.iter().find(|copy| copy.global == global_id) {
                value = SymbolValue::resolved(copy.address);
                copied = true;
                if !self.lld {
                    weak = copy.weak;
                }
            }
        }
        (value, (copied, canonical, weak))
    }
    /// A table or header that the image does not have. Its name gets no row.
    fn unused_anchor(&self, name: &[u8]) -> bool {
        name == b"_GLOBAL_OFFSET_TABLE_"
            && self.layout.synthetic.got_sec.is_none()
            && self.layout.dyn_info.is_none()
            && !self.symbols.by_name.contains_key(b".got.plt".as_slice())
            || self.headers.missing(name)
    }
    /// The file that needs the start or end of a section without a place.
    fn unplaced_bound(&self, global: &Global<'link>) -> Option<FileId> {
        match global.strong_ref() {
            Some(StrongReference::File(file)) if !self.shared && self.symbols.unplaced_start_stop(global.name()) => {
                Some(file)
            }
            _ => None,
        }
    }
    /// A Thumb alias has its low bit set. An IFUNC's stub replaces the
    /// value, and the flag says so.
    fn anchor_value(&self, id: GlobalId, value: u64) -> (u64, bool) {
        let synthetic = &self.layout.synthetic;
        if let Some(slot) = synthetic.iplt.slots.get(&GotTarget::global(id)).copied() {
            return (self.prep.ifunc_address(slot, synthetic.iplt_addr, synthetic.igot_addr), true);
        }
        let thumb = self.script_thumb.as_ref().is_some_and(|aliases| aliases.contains(&id));
        (value | u64::from(thumb), false)
    }
    /// Values wrap at the address size, but x32 keeps all bits.
    fn anchor_word(&self, value: u64) -> SymbolValue {
        if self.prep.arch == Arch::X32 || !self.prep.arch.is_32bit() {
            return SymbolValue::resolved(value);
        }
        SymbolValue::resolved(u64::from(value as u32))
    }
    #[inline(always)]
    pub fn resolve_general(
        &self,
        global_index: usize,
        (global, assigned): (&mut Global<'link>, &mut SymbolValue),
    ) -> Result<Option<GlobalOut<'link>>> {
        let outsecs = &self.layout.sections.outsecs;
        let placements = &self.layout.sections.placements;
        let merge = &self.layout.sections.merge;
        let iplt = &self.layout.synthetic.iplt;
        match global.def {
            Definition::Section(reference) => {
                let object = &self.files[reference.file.index()];
                let symbol = &object.symbols[reference.sym.index()];
                let placed = placed_section(object, reference, placements[reference.file.index()]);
                self.prep.note_merge_section(symbol, placed);
                if placed.is_some_and(|(_, placement)| placement.out_sec == DROPPED) {
                    *assigned = SymbolValue::ZERO;
                    return Ok(None);
                }
                let value = if let Some(section) = unwind_section(placed) {
                    self.layout
                        .eh_frame_label(InputSectionId::new(reference.file, section), symbol.st_value)
                        .context("unwind symbol has no output section")?
                } else {
                    section_sym_value(object, reference, placed, outsecs, merge, self.deletions).with_context(|| {
                        format!("resolving symbol {} in {}", String::from_utf8_lossy(global.name()), object.name)
                    })?
                };
                let ifunc_target = GotTarget::global(GlobalId::from_usize_unchecked(global_index));
                let canonical_ifunc = self.prep.canonical_ifunc(symbol, iplt, ifunc_target);
                *assigned = self.callable_value(symbol, ifunc_target, value);
                if !self.prep.emit_symtab {
                    return Ok(None);
                }
                let stub = canonical_ifunc.then_some(*assigned);
                let row = self.section_record(global, reference, (object, symbol, placed), value, stub)?;
                Ok(row)
            }
            Definition::Common { size, .. } => {
                let value = assigned.resolved_value();
                if !self.prep.emit_symtab {
                    return Ok(None);
                }
                Ok(Some(self.common_record(global, value, size)))
            }
            Definition::Absolute { value, size, sym_type, .. } => {
                *assigned = SymbolValue::resolved(value);
                if !self.prep.emit_symtab {
                    return Ok(None);
                }
                Ok(Some(self.absolute_record(global, value, size, sym_type)))
            }
            Definition::DiscardedCommon { .. } => {
                *assigned = SymbolValue::ZERO;
                Ok(None)
            }
            Definition::WeakUndef => {
                let id = GlobalId::from_usize_unchecked(global_index);
                // ld.lld never declares a name only a dropped ONLY_IF body assigns.
                if self.inactive_provides.as_ref().is_some_and(|names| names.contains(&id))
                    || self.lld && self.rejected.get(&id).is_some_and(|original| original.original.is_none())
                {
                    *assigned = SymbolValue::ZERO;
                    return Ok(None);
                }
                if self.headers.missing(global.name()) {
                    *assigned = SymbolValue::ZERO;
                    return Ok(None);
                }
                if global.name() == b"_DYNAMIC" && self.prep.arch.is_aarch64() && self.layout.dyn_info.is_some() {
                    global.def = Definition::LinkerDefined;
                    return self.resolve_general(global_index, (global, assigned));
                }
                *assigned = SymbolValue::ZERO;
                if !self.prep.emit_symtab {
                    return Ok(None);
                }
                Ok(self.weak_record(global, global_index))
            }
            Definition::DeferredUndef => {
                *assigned = SymbolValue::ZERO;
                if !self.prep.emit_symtab {
                    return Ok(None);
                }
                Ok(self.deferred_record(global, global_index))
            }
            Definition::Dynamic { sym_type, size, weak, source } => {
                if source.dso().is_none() && self.unused_discarded_copy(global_index, global) {
                    *assigned = SymbolValue::ZERO;
                    return Ok(None);
                }
                *assigned = SymbolValue::ZERO;
                let (value, found) = self.dynamic_value(GlobalId::from_usize_unchecked(global_index), weak);
                *assigned = value;
                if !self.prep.emit_symtab {
                    return Ok(None);
                }
                Ok(self.dynamic_record(global, global_index, value, (sym_type, size), found))
            }
            Definition::LinkerDefined => {
                if self.unused_anchor(global.name()) {
                    *assigned = SymbolValue::ZERO;
                    return Ok(None);
                }
                if let Some(file) = self.unplaced_bound(global) {
                    return Err(bald_error::resolution(format!(
                        "undefined symbol: {}\n>>> referenced by {}",
                        String::from_utf8_lossy(global.name()),
                        self.files[file.index()].name
                    )));
                }
                let value = self.linker_value(global.name())?;
                let (raw, stub) = self.anchor_value(GlobalId::from_usize_unchecked(global_index), value);
                *assigned = self.anchor_word(raw);
                if !self.prep.emit_symtab {
                    return Ok(None);
                }
                Ok(self.linker_record(global, global_index, raw, stub))
            }
        }
    }
    pub fn resolve_fast<const RELAXED: bool>(
        &self,
        global_index: usize,
        (global, assigned): (&mut Global<'link>, &mut SymbolValue),
    ) -> Result<Option<FastGlobalOut<'link>>> {
        if let Definition::Section(reference) = global.def {
            let object = &self.files[reference.file.index()];
            let symbol = &object.symbols[reference.sym.index()];
            let shndx = symbol.st_shndx;
            if shndx != SHN_UNDEF
                && shndx < SHN_LORESERVE
                && symbol.sym_type() != STT_GNU_IFUNC
                && let Some(placement) = self.layout.sections.placements[reference.file.index()].get(shndx as usize)
                && placement.out_sec.output_section().is_some()
            {
                let section = InputSectionId::from_usize_unchecked(reference.file.index(), shndx as usize);
                let offset =
                    if RELAXED { self.deletions.remap(section, symbol.st_value.into()).get() } else { symbol.st_value };
                let value = self.layout.sections.outsecs[placement.out_sec.output_index()]
                    .addr
                    .wrapping_add(placement.offset)
                    .wrapping_add(offset);
                let value = if object.elf32 { value as u32 as u64 } else { value };
                *assigned = SymbolValue::resolved(value);
                let (out_shndx, index) = symbol_section(self.prep.sec_shndx[placement.out_sec.output_index()]);
                return Ok(Some(FastGlobalOut {
                    symbol: Sym {
                        st_name: index,
                        st_info: global.defined_info(plain_binding(symbol.st_info, self.gnu_unique)),
                        st_other: global.visibility()
                            | (u8::from(global.variant_cc) << 7)
                            | (symbol.st_other & self.prep.other_mask),
                        st_shndx: out_shndx,
                        st_value: if symbol.sym_type() == STT_TLS {
                            self.prep.tls_offset(symbol, value, object.name)?
                        } else {
                            value
                        },
                        // Unrelaxed, no deletion moves or resizes a symbol.
                        st_size: if RELAXED {
                            self.deletions.remap_size(section, symbol.st_value, symbol.st_size)
                        } else {
                            symbol.st_size
                        },
                    },
                    name: global.name(),
                }));
            }
        }
        fn compact(record: Option<GlobalOut<'_>>) -> Option<FastGlobalOut<'_>> {
            let record = record?;
            Some(FastGlobalOut { symbol: record.symbol, name: record.name })
        }
        Ok(compact(self.resolve_general(global_index, (global, assigned))?))
    }
}
