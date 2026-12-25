//! The record of one dynamic symbol.

use anyhow::Result;
use bald_elf_abi::Sym;
use bald_elf_types::{
    Arch, SHF_ALLOC, SHN_ABS, SHN_UNDEF, STB_GLOBAL, STB_WEAK, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE, STT_OBJECT,
    STT_TLS, plain_binding,
};
use bald_error::InternalErrorExt as _;
use bald_error::implementation::integer_context as int_context;
use bald_got_key::GotTarget;
use bald_input_types::{FileRef, GlobalId, InputSectionId, InputSymbolId, ObjectFile};
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC, Placement};
use bald_layout_types::{CopyAlias, DynStringOffset, DynamicMetadata, Layout};
use bald_resolve_types::{Definition, Global, Resolution, ScriptSection};
use rustc_hash::FxHashMap;

/// The type and binding, the section, the size and the value of a symbol.
type Fields = (u8, u16, u64, u64);

/// What the records of the dynamic symbols are made from.
pub struct Records<'a, 'link> {
    pub files: &'a [FileRef<'link>],
    pub resolution: &'a Resolution<'link>,
    pub layout: &'a Layout<'link>,
    pub dynamic: &'a DynamicMetadata,
    pub script_metadata: Option<&'a FxHashMap<GlobalId, (u8, u64)>>,
    /// The index in the section header table of each output section.
    pub sec_shndx: &'a [u16],
    pub common_shndx: u16,
    /// The address, end and header index of each allocated section, in ascending order.
    pub by_addr: &'a [(u64, u64, u16)],
    pub image_end: u64,
    pub copy_addresses: &'a FxHashMap<GlobalId, (u64, u16, bool)>,
    pub inspect_ifunc_aliases: bool,
    pub marker_sections: &'a FxHashMap<GlobalId, Option<usize>>,
}

/// The first output section with the name that each start/stop marker bounds.
pub fn marker_sections(resolution: &Resolution<'_>, outsecs: &[OutputSection]) -> FxHashMap<GlobalId, Option<usize>> {
    let mut sections = FxHashMap::default();
    if resolution.start_stop_defined.is_empty() {
        return sections;
    }
    let mut named = FxHashMap::default();
    for (index, section) in outsecs.iter().enumerate() {
        named.entry(section.name.as_ref()).or_insert(index);
    }
    for &id in &resolution.start_stop_defined {
        if let Some(suffix) = bald_resolve_types::start_stop_suffix(resolution.globals[id.index()].name())
            && !resolution.is_defsym_alias(id)
        {
            sections.insert(id, named.get(resolution.start_stop_section(suffix)).copied());
        }
    }
    sections
}

/// Which allocated output section an address falls in, as ld and lld
/// place a script symbol: inside one first, then the one ending there
/// (`_end` after `.bss`), then one starting there. TLS sections hold
/// offsets, not places.
pub fn section_at(by_addr: &[(u64, u64, u16)], value: u64) -> Option<u16> {
    let below = &by_addr[..by_addr.partition_point(|&(addr, _, _)| addr <= value)];
    (below.iter().rev())
        .find(|&&(addr, end, _)| addr <= value && value < end)
        .or_else(|| (below.iter().rev()).find(|&&(addr, end, _)| end == value && addr < end))
        .or_else(|| below.last().filter(|&&(addr, _, _)| addr == value))
        .map(|&(_, _, shndx)| shndx)
}

impl Records<'_, '_> {
    fn section_of_value(&self, value: u64) -> Option<u16> {
        section_at(self.by_addr, value)
    }

    /// The symbol of an object whose changes the entry of this global has to follow.
    /// Fixed-size aliases must not own their target's repairs.
    pub fn owner(&self, gidx: GlobalId) -> Option<InputSymbolId> {
        if let Definition::Section(r) = self.resolution.globals[gidx.index()].def
            && !self.resolution.is_defsym_alias(gidx)
        {
            Some(r)
        } else {
            None
        }
    }

    /// One entry.
    #[inline(always)]
    pub fn entry(&self, gidx: GlobalId, name_off: DynStringOffset) -> Result<Sym> {
        validate_name_offset(name_off, self.dynamic.dynstr.len())?;
        let g = self
            .resolution
            .globals
            .get(gidx.index())
            .internal_context("internal error: dynamic symbol references missing global")?;
        let (st_info, st_shndx, st_size, st_value) = self.fields(gidx, g)?;
        let (st_info, st_size) = self.kept(gidx, st_info, st_size);
        Ok(Sym { st_name: name_off.get(), st_info, st_other: self.other(gidx, g), st_shndx, st_value, st_size })
    }

    #[inline(always)]
    fn fields(&self, gidx: GlobalId, g: &Global<'_>) -> Result<Fields> {
        let (alias_resolver, script_resolver) = self.resolvers(gidx, g);
        Ok(match g.def {
            Definition::Dynamic { sym_type, size, weak, .. } => self.import(gidx, g, sym_type, size, weak),
            Definition::Section(r) => self.object(gidx, g, r, alias_resolver)?,
            Definition::Common { size, .. } => self.common(gidx, g, size),
            Definition::LinkerDefined => self.linker(gidx, g, script_resolver),
            Definition::DiscardedCommon { size } => ((STB_GLOBAL << 4) | STT_OBJECT, SHN_ABS, size, 0),
            Definition::Absolute { value, size, sym_type, .. } => ((STB_GLOBAL << 4) | sym_type, SHN_ABS, size, value),
            Definition::WeakUndef | Definition::DeferredUndef => self.undefined(gidx, g),
        })
    }

    /// The type and size, some of which a script's definition keeps from the library's symbol that it replaces.
    #[inline(always)]
    fn kept(&self, gidx: GlobalId, info: u8, size: u64) -> (u8, u64) {
        if self.dynamic.lld {
            return (info, size);
        }
        match self.resolution.original_script_defs.get(&gidx) {
            // `foo = 1` keeps the library's type, `foo = f` takes `f`'s.
            Some(&Definition::Dynamic { sym_type, size, .. }) if info & 0xf == STT_NOTYPE => (info | sym_type, size),
            Some(&Definition::Dynamic { size, .. }) => (info, size),
            _ => (info, size),
        }
    }

    /// The visibility, and what the calling convention needs.
    #[inline(always)]
    fn other(&self, gidx: GlobalId, g: &Global<'_>) -> u8 {
        let arch = self.layout.target.arch;
        // Resolution already merged declaration visibility at the winner.
        let mut st_other = g.visibility();
        if arch.variant_cc().is_some() && g.variant_cc {
            st_other |= 0x80;
        }
        if matches!(arch, Arch::Ppc64 | Arch::Ppc64Be) {
            st_other |= self.local_entry(gidx, g);
        }
        st_other
    }

    /// ppc64 also publishes where the definition's local entry point is.
    fn local_entry(&self, gidx: GlobalId, g: &Global<'_>) -> u8 {
        if self.layout.synthetic.iplt.canonical.contains(&GotTarget::global(gidx)) {
            return 0;
        }
        if let Definition::Section(r) = g.def {
            self.files[r.file.index()].symbols[r.sym.index()].st_other & 0xe0
        } else {
            self.dynamic.dynsym_undef_overrides.get(&gidx).map_or(0, |&(attributes, _)| (attributes >> 8) as u8)
        }
    }

    /// Whether an alias of an IFUNC exports the resolver, and the resolver behind a symbol of the linker.
    #[inline(always)]
    fn resolvers(&self, gidx: GlobalId, g: &Global<'_>) -> (Option<bool>, Option<u64>) {
        let Self { files, resolution, layout, dynamic, inspect_ifunc_aliases, .. } = *self;
        let arch = layout.target.arch;
        let pic = layout.dynamic.shared || layout.image.pie;
        let iplt = &layout.synthetic.iplt;
        // LLD copies an alias's export metadata after choosing the native
        // target's canonical address. An alias-only demand cannot change it.
        let alias_owner = (inspect_ifunc_aliases
            && match g.def {
                Definition::Section(origin) => {
                    files[origin.file.index()].symbols[origin.sym.index()].sym_type() == STT_GNU_IFUNC
                }
                Definition::LinkerDefined => {
                    resolution.script_symbol(gidx).is_some_and(|symbol| symbol.sym_type == STT_GNU_IFUNC)
                }
                Definition::Common { .. }
                | Definition::DiscardedCommon { .. }
                | Definition::Absolute { .. }
                | Definition::WeakUndef
                | Definition::DeferredUndef
                | Definition::Dynamic { .. } => false,
            })
        .then(|| bald_layout_ifunc_aliases::lld::native_owner(files, resolution, gidx))
        .flatten();
        let alias_resolver = alias_owner.map(|owner| {
            !iplt.slots.contains_key(&GotTarget::global(owner))
                || exports_ifunc_resolver(
                    layout,
                    dynamic.lld,
                    resolution.globals[owner.index()].visibility(),
                    iplt.canonical.contains(&GotTarget::global(owner)),
                )
        });
        let script_resolver = ((pic || !dynamic.lld)
            && (alias_owner.is_some()
                || iplt.resolver_words.contains(&GotTarget::global(gidx))
                || arch.is_x86_family()
                || !dynamic.lld && (arch.is_aarch64() || arch.is_riscv()))
            && matches!(g.def, Definition::LinkerDefined)
            && alias_resolver.unwrap_or_else(|| !iplt.canonical.contains(&GotTarget::global(gidx))))
        .then(|| {
            iplt.slots
                .get(&GotTarget::global(gidx))
                .and_then(|slot| layout.synthetic.iplt_resolvers.get(slot.index()))
                .copied()
        })
        .flatten();
        (alias_resolver, script_resolver)
    }

    /// A symbol that a shared library defines.
    #[inline(always)]
    fn import(&self, gidx: GlobalId, g: &Global<'_>, resolved_type: u8, size: u64, weak: bool) -> Fields {
        let Self { resolution, layout, dynamic, copy_addresses, .. } = *self;
        let shared = layout.dynamic.shared;
        let assigned = resolution.values.get(gidx);
        let (sym_type, size) =
            dynamic.dynsym_undef_overrides.get(&gidx).copied().unwrap_or((u16::from(resolved_type), size));
        let sym_type = sym_type as u8;
        let copy = copy_addresses.get(&gidx);
        #[expect(clippy::unnecessary_get_then_check, reason = "Aeneas has no model of contains_key")]
        let plt = dynamic.plt_map.get(&gidx).is_some();
        let (shndx, value, size) = match copy {
            Some(&(address, shndx, _)) => (shndx, address, size),
            // A canonical PLT address is published only for imports
            // whose address is taken in a dynamic executable.
            None if plt && !shared && dynamic.canonical_plts.contains(&gidx) => {
                (SHN_UNDEF, assigned.resolved_value(), 0)
            }
            None => (SHN_UNDEF, 0, 0),
        };
        // IFUNC is a property of a definition (GNU ld PR 10426).
        let sym_type = undefined_type(sym_type, shndx);
        let weak = if !dynamic.lld
            && let Some(&(_, _, weak)) = copy
        {
            weak
        } else {
            weak
        };
        let bind = if g.lost_copy == bald_resolve_types::LostCopy::Unique && layout.dynamic.gnu_unique {
            bald_elf_types::STB_GNU_UNIQUE
        } else if weak {
            STB_WEAK
        } else {
            STB_GLOBAL
        };
        ((bind << 4) | sym_type, shndx, size, value)
    }

    /// The section and the size of an object's symbol.
    #[inline(always)]
    fn span(&self, obj: &ObjectFile, r: InputSymbolId, sym: &Sym) -> Result<(u16, u64)> {
        if sym.is_abs() {
            return Ok((SHN_ABS, sym.st_size));
        }
        let layout = self.layout;
        let section = obj
            .sym_real_section(r.sym.index())
            .internal_context("internal error: dynamic symbol definition has no input section")?;
        // The size shrinks with the bytes relaxation deleted inside
        // the symbol, as in `.symtab` (GNU ld shrinks both).
        let size =
            layout.relocations.deletions.remap_size(InputSectionId::new(r.file, section), sym.st_value, sym.st_size);
        let placements = layout
            .sections
            .placements
            .get(r.file.index())
            .internal_context("internal error: dynamic symbol references missing placement")?;
        let p = placements
            .get(section.index())
            .internal_context("internal error: dynamic symbol references missing placement")?;
        Ok((self.header_index(p)?, size))
    }

    /// The index in the section header table for what is placed here.
    #[inline(always)]
    fn header_index(&self, p: &Placement) -> Result<u16> {
        let Self { layout, sec_shndx, .. } = *self;
        Ok(if p.out_sec == DROPPED {
            SHN_ABS
        } else if p.out_sec == EH_FRAME_SEC {
            layout
                .synthetic
                .eh_sec
                .and_then(|section| sec_shndx.get(section.index()).copied())
                .internal_context("internal error: unwind dynamic symbol has no output section")?
        } else if p.out_sec == MERGE_SEC {
            let merge_index = usize::try_from(p.offset)
                .map_err(|error| int_context(error, "merge-fragment index exceeds address space"))?;
            let fm = layout
                .sections
                .merge
                .get(merge_index)
                .internal_context("internal error: dynamic symbol references missing merge fragments")?;
            *sec_shndx
                .get(fm.outsec.index())
                .internal_context("internal error: merge fragments reference missing output section")?
        } else {
            *sec_shndx
                .get(p.out_sec.output_index())
                .internal_context("internal error: dynamic symbol placement references missing output section")?
        })
    }

    /// The address of an object's symbol, or its offset in thread-local storage.
    #[inline(always)]
    fn address(
        &self,
        gidx: GlobalId,
        g: &Global<'_>,
        sym: &Sym,
        resolver: Option<u64>,
        alias_resolver: Option<bool>,
    ) -> u64 {
        let Self { layout, dynamic, .. } = *self;
        let iplt = &layout.synthetic.iplt;
        let tls_vaddr = layout.synthetic.tls.map_or(0, |tls| tls.vaddr);
        let assigned = self.resolution.values.get(gidx);
        // Resolver-routed GOT references load their result from an IRELATIVE
        // slot. Export its resolver too, so aliases and other modules
        // obtain the same function address.
        let pic_ifunc = resolver.is_some()
            && (iplt.resolver_words.contains(&GotTarget::global(gidx))
                || alias_resolver.unwrap_or_else(|| {
                    exports_ifunc_resolver(
                        layout,
                        dynamic.lld,
                        g.visibility(),
                        iplt.canonical.contains(&GotTarget::global(gidx)),
                    )
                }));
        if let Some(resolver) = resolver.filter(|_| pic_ifunc) {
            resolver
        } else if sym.sym_type() == STT_TLS && sym.is_abs() {
            // An absolute TLS value is already a module-relative offset.
            assigned.resolved_value()
        } else if sym.sym_type() == STT_TLS {
            // TLS offsets are ELF-width modular differences, including
            // unusual STT_TLS definitions outside a TLS input section.
            assigned.resolved_value().wrapping_sub(tls_vaddr)
        } else {
            assigned.resolved_value()
        }
    }

    /// A symbol that an object defines in one of its sections.
    #[inline(always)]
    fn object(&self, gidx: GlobalId, g: &Global<'_>, r: InputSymbolId, alias_resolver: Option<bool>) -> Result<Fields> {
        let Self { files, resolution, layout, dynamic, .. } = *self;
        let file_index = r.file.index();
        let obj =
            files.get(file_index).internal_context("internal error: dynamic symbol references missing input file")?;
        let sym = obj
            .symbols
            .get(r.sym.index())
            .internal_context("internal error: dynamic symbol references missing input symbol")?;
        let (mut shndx, mut size) = self.span(obj, r, sym)?;
        let resolver = (sym.sym_type() == STT_GNU_IFUNC).then(|| ifunc_resolver(layout, obj, r, sym));
        let value = self.address(gidx, g, sym, resolver, alias_resolver);
        let mut info = g.defined_info(plain_binding(sym.st_info, layout.dynamic.gnu_unique));
        if !dynamic.lld
            && let Some(&(kind, original_size)) = dynamic.dynsym_undef_overrides.get(&gidx)
        {
            info = (info & 0xf0) | kind as u8;
            if sym.st_size == 0 {
                size = original_size;
            }
        }
        // An IFUNC this module binds itself exports the address its
        // own references use — its `.iplt` stub, which another
        // module calls as a function. ELFv1
        // exports the original resolver descriptor: copying an .igot
        // descriptor during eager binding would copy unfilled words.
        if resolver.is_some_and(|resolver| value != resolver) {
            info = (info & 0xf0) | STT_FUNC;
            size = 0;
            shndx = self.section_of_value(value).unwrap_or(shndx);
        }
        // An alias is its own GLOBAL, zero-sized symbol. Inheriting
        // UNIQUE would coalesce unrelated RTLD_LOCAL plugin groups.
        if resolution.is_defsym_alias(gidx) {
            size = 0;
            info = (STB_GLOBAL << 4) | (info & 0xf);
        }
        Ok((info, shndx, size, value))
    }

    #[inline(always)]
    fn common(&self, gidx: GlobalId, g: &Global<'_>, size: u64) -> Fields {
        let Self { resolution, layout, dynamic, sec_shndx, common_shndx, .. } = *self;
        let outsecs = &layout.sections.outsecs;
        let tls_vaddr = layout.synthetic.tls.map_or(0, |tls| tls.vaddr);
        let assigned = resolution.values.get(gidx);
        let tls = g.tls & bald_resolve_types::TLS_COMMON != 0;
        let section = if tls {
            outsecs
                .iter()
                .position(|s| {
                    s.flags & bald_elf_types::SHF_TLS != 0
                        && assigned.resolved_value() >= s.addr
                        && assigned.resolved_value() < s.addr + s.size
                })
                .map(|i| sec_shndx[i])
                .unwrap_or(0)
        } else {
            common_shndx
        };
        (
            (STB_GLOBAL << 4) | g.common_type(dynamic.lld),
            section,
            size,
            assigned.resolved_value().wrapping_sub(if tls { tls_vaddr } else { 0 }),
        )
    }

    /// A symbol of the linker, a script or an alias.
    #[inline(always)]
    fn linker(&self, gidx: GlobalId, g: &Global<'_>, script_resolver: Option<u64>) -> Fields {
        let Self { files, resolution, layout, dynamic, script_metadata, sec_shndx, by_addr, image_end, .. } = *self;
        let arch = layout.target.arch;
        let outsecs = &layout.sections.outsecs;
        let iplt = &layout.synthetic.iplt;
        let tls_vaddr = layout.synthetic.tls.map_or(0, |tls| tls.vaddr);
        let assigned = resolution.values.get(gidx);
        (
            (resolution
            .rejected_symbols
            .get(&gidx)
            .map_or(STB_GLOBAL, |o| {
                bald_script_rejected::binding(
                    o,
                    files,
                    g.strong_reference().is_some()
                        || resolution.undefined_assigned.binary_search(&gidx).is_err(),
                )
            })
            << 4)
            // Deferred aliases keep their target's type, as in .symtab.
            | if let Some(&(kind, _)) = script_metadata.and_then(|metadata| metadata.get(&gidx)) {
                // The address of an IFUNC that has a PLT entry is that entry's.
                let entry = script_resolver.is_none() && iplt.slots.contains_key(&GotTarget::global(gidx));
                if kind == STT_GNU_IFUNC && entry { STT_FUNC } else { kind }
            } else if let Some(target) = resolution.aliased_layout_target(g.name())
            {
                match resolution.globals[target.index()].def {
                    Definition::Dynamic { sym_type, .. } => sym_type,
                    Definition::Section(_) | Definition::Common { .. } | Definition::LinkerDefined | Definition::Absolute { .. } | Definition::WeakUndef | Definition::DeferredUndef | Definition::DiscardedCommon { .. } => STT_OBJECT,
                }
            } else {
                // A script assignment's, as in .symtab.
                resolution.script_symbol(gidx).map_or(STT_NOTYPE, |s| {
                    if s.sym_type == STT_GNU_IFUNC && script_resolver.is_none()
                        && iplt.slots.contains_key(&GotTarget::global(gidx))
                    {
                        STT_FUNC
                    } else {
                        s.sym_type
                    }
                })
            },
            // Only synthesized markers take their section from their
            // spelling. Explicit aliases and script assignments can
            // use a marker-shaped name for an entirely different value.
            match self.marker_sections.get(&gidx) {
                Some(section) => {
                    section
                        .map(|section| sec_shndx[section])
                        // Renamed on output (`data` in `.mbind.data`).
                        .or_else(|| {
                            let value = assigned.resolved_value();
                            (value != 0).then(|| self.section_of_value(value)).flatten()
                        })
                        .unwrap_or(SHN_ABS)
                }
                // A script symbol whose value moves with the image (one
                // assigned in an output section, or from an address)
                // belongs to the section it falls in, so the loader
                // relocates it; only a fixed value is absolute.
                None if resolution.script_symbol(gidx).is_some_and(|s| s.sym_type == STT_GNU_IFUNC)
                    && iplt.slots.contains_key(&GotTarget::global(gidx)) =>
                {
                    self.section_of_value(script_resolver.unwrap_or_else(|| assigned.resolved_value()))
                        .unwrap_or(SHN_ABS)
                }
                None if dynamic.lld && g.name() == b"__global_pointer$" && resolution.script_symbol(gidx).is_none() => {
                    outsecs.iter().position(|s| s.name.as_ref() == b".sdata").map_or(1, |index| sec_shndx[index])
                }
                None if !dynamic.lld
                    && g.name() == b"__executable_start"
                    && resolution.script_symbol(gidx).is_none()
                    && resolution.absolute_assigned.binary_search(&gidx).is_err()
                    && !resolution.is_defsym_alias(gidx) =>
                {
                    outsecs
                        .iter()
                        .enumerate()
                        .filter(|&(i, section)| section.flags & SHF_ALLOC != 0 && sec_shndx[i] != 0)
                        .min_by_key(|&(i, _)| sec_shndx[i])
                        .map_or(SHN_ABS, |(i, _)| sec_shndx[i])
                }
                None if resolution.undefined_assigned.binary_search(&gidx).is_ok() => SHN_UNDEF,
                // `--defsym g=v+8` moves with the image. GNU ld writes
                // SHN_ABS, to which glibc doesn't add the load address.
                // Any section will do for an address outside of all.
                None if resolution.moving_absolute_assigned.binary_search(&gidx).is_ok()
                    && resolution.absolute_assigned.binary_search(&gidx).is_err() =>
                {
                    let value = assigned.resolved_value();
                    let below = by_addr.partition_point(|&(addr, _, _)| addr <= value);
                    let nearest = by_addr[..below].last().or(by_addr.first()).map(|&(_, _, shndx)| shndx);
                    self.section_of_value(value).or(nearest).unwrap_or(SHN_ABS)
                }
                // Layout has evaluated import aliases against COPY/PLT storage.
                // Its owner supersedes the pre-layout expression classification.
                None if let Some(&index) =
                    resolution.script_sections.as_deref().and_then(|indices| indices.get(&gidx)) =>
                {
                    if index == bald_resolve_types::SCRIPT_ABSOLUTE {
                        SHN_ABS
                    } else {
                        sec_shndx.get(index as usize).copied().filter(|&index| index != 0).unwrap_or(SHN_ABS)
                    }
                }
                // Placed as in .symtab: absolute, or where ld.lld puts
                // `f + 1` (in `f`'s section).
                None if let Some(script) = resolution.script_symbol(gidx)
                    && script.section != ScriptSection::Evaluated =>
                {
                    match script.section {
                        ScriptSection::RelativeTo(base) => resolution
                            .script_sections
                            .as_deref()
                            .and_then(|sections| sections.get(&gidx))
                            .and_then(|&index| sec_shndx.get(index as usize).copied())
                            .or_else(|| self.section_of_value(resolution.values.get(base).resolved_value()))
                            .unwrap_or(SHN_ABS),
                        ScriptSection::Evaluated | ScriptSection::Absolute => SHN_ABS,
                    }
                }
                None if resolution.absolute_assigned.binary_search(&gidx).is_ok() => SHN_ABS,
                None => resolution
                    .script_sections
                    .as_deref()
                    .and_then(|indices| indices.get(&gidx))
                    .and_then(|&index| match index {
                        bald_resolve_types::SCRIPT_ABSOLUTE => Some(SHN_ABS),
                        index => sec_shndx.get(index as usize).copied(),
                    })
                    .filter(|&index| index != 0)
                    .or_else(|| {
                        self.section_of_value(bald_layout_symbol_range::lookup_address(
                            bald_layout_symbol_range::array_lookup_name(g.name(), outsecs),
                            assigned.resolved_value(),
                            image_end,
                            arch,
                            !dynamic.lld,
                            resolution.script_symbol(gidx).is_none(),
                        ))
                    })
                    .unwrap_or(SHN_ABS),
            },
            script_metadata.and_then(|metadata| metadata.get(&gidx)).map_or(0, |&(_, size)| size),
            // A thread-local's value is its offset in the TLS segment.
            match resolution.script_symbol(gidx) {
                Some(script) if script.sym_type == STT_TLS => assigned.resolved_value().wrapping_sub(tls_vaddr),
                _ => script_resolver.unwrap_or_else(|| assigned.resolved_value()),
            },
        )
    }

    #[inline(always)]
    fn undefined(&self, gidx: GlobalId, g: &Global<'_>) -> Fields {
        let dynamic = self.dynamic;
        // Preserve the original GLOBAL binding for a naked strong
        // undefined symbol; genuine weak imports remain WEAK.
        let bind = if g.strong_reference().is_some() { STB_GLOBAL } else { STB_WEAK };
        let sym_type = dynamic
            .dynsym_undef_overrides
            .get(&gidx)
            .map(|metadata| metadata.0 as u8)
            .unwrap_or_else(|| g.unresolved_type());
        ((bind << 4) | undefined_type(sym_type, SHN_UNDEF), SHN_UNDEF, 0, 0)
    }
}

/// Where an IFUNC's resolver is: its definition's address in the output,
/// after any relaxation before it in its section.
fn ifunc_resolver(layout: &Layout<'_>, obj: &ObjectFile, r: InputSymbolId, sym: &Sym) -> u64 {
    let Some(section) = obj.sym_real_section(r.sym.index()) else {
        return 0;
    };
    let Some(placements) = layout.sections.placements.get(r.file.index()) else {
        return 0;
    };
    let Some(p) = placements.get(section.index()) else {
        return 0;
    };
    if p.out_sec.output_section().is_none() {
        return 0;
    }
    let value = layout.relocations.deletions.remap(InputSectionId::new(r.file, section), sym.st_value.into()).get();
    layout.sections.outsecs[p.out_sec.output_index()].addr + p.offset + value
}

/// A DSO-side alias of a copy-relocated symbol, exported at the copy.
pub fn alias_symbol(
    alias: &CopyAlias,
    dynamic: &DynamicMetadata,
    copies: &FxHashMap<GlobalId, (u64, u16, bool)>,
) -> Result<Sym> {
    validate_name_offset(alias.name, dynamic.dynstr.len())?;
    let copy = dynamic
        .copies
        .get(alias.copy.index())
        .internal_context("internal error: dynamic-symbol alias references missing copy")?;
    let &(copy_value, shndx, _) = copies
        .get(&copy.global)
        .internal_context("internal error: dynamic-symbol alias references a copy without an address")?;
    Ok(Sym {
        st_name: alias.name.get(),
        st_info: (if alias.weak { STB_WEAK } else { STB_GLOBAL } << 4) | alias.sym_type,
        st_other: 0,
        st_shndx: shndx,
        st_value: copy_value,
        st_size: alias.size,
    })
}

fn exports_ifunc_resolver(layout: &Layout<'_>, lld: bool, visibility: u8, canonical: bool) -> bool {
    let arch = layout.target.arch;
    let pic = layout.dynamic.shared || layout.image.pie;
    // ELFv1 exports descriptors.
    let descriptors = arch == Arch::Ppc64V1;
    let x86_64 = arch == Arch::X86_64;
    let arm64_or_riscv = arch.is_aarch64() || arch.is_riscv();
    let stub_in_words = matches!(arch, Arch::S390x | Arch::LoongArch64 | Arch::LoongArch32);
    if descriptors || x86_64 && !canonical {
        return true;
    }
    // A PIC image's PC-relative IFUNC address is its stub (PR 34256), which
    // its words hold too: export that.
    if pic && canonical {
        return false;
    }
    (!lld || !canonical)
        && (pic || arm64_or_riscv && !canonical)
        && (arch.is_x86_family() || arch.is_arm() || arch.is_ppc64() || arm64_or_riscv)
        // A protected IFUNC binds locally (GNU ld PR 33260): export the
        // address the library's own words use. s390x and LoongArch words
        // name the `.iplt` stub, so those export it as a function.
        || !lld && layout.dynamic.shared && visibility == 3 && !stub_in_words
}

pub fn validate_name_offset(offset: DynStringOffset, dynstr_len: usize) -> Result<()> {
    if offset.index() >= dynstr_len {
        return Err(bald_error::internal("internal error: dynamic-symbol name extends past .dynstr"));
    }
    Ok(())
}

/// An undefined symbol is a function, never an IFUNC: IFUNC is a property of
/// a definition, which the loader finds elsewhere (GNU ld PR 10426).
#[inline(always)]
fn undefined_type(sym_type: u8, shndx: u16) -> u8 {
    if sym_type == STT_GNU_IFUNC && shndx == SHN_UNDEF { STT_FUNC } else { sym_type }
}
