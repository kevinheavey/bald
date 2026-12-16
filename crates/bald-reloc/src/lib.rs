//! Relocation classification shared by layout and output: GOTPCREL/TLS relaxation,
//! preemptibility, GOT/IPLT/import demands, and consistent counting/application.
//! Per-target scan dispatch lives in `bald-layout-dyn-scan`.
pub mod memtag;
use anyhow::{Result, bail};
use bald_elf_types::{
    Arch, R_386_PC32, R_386_SIZE32, R_X86_64_PC32, R_X86_64_SIZE32, R_X86_64_SIZE64, SHF_WRITE, STT_GNU_IFUNC,
    STT_SECTION,
};
use bald_got_types::{AddressEntry, GotTarget};
use bald_input_types::{
    DynamicSymbolId, FileId, FileRef, GlobalId, InputSectionId, InputSymbolId, ObjectFile, SectionRelocationId,
    SymbolId, SymbolValue,
};
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::{Deletions, Placement};
use bald_layout_records::relr::EntrySize;
use bald_layout_types::{CopyRelocation, DynamicMetadata, DynsymMap, GlobalSet, PltSlotId};
use bald_reloc_scan::{
    GF_BASE_REL, GF_DYNAMIC, GF_IFUNC, GF_INTERPOSABLE, GF_NOTEXT_WORD, GF_RELAXABLE, GF_UNDEFINED_WEAK, target_of,
};
use bald_resolve_types::{Definition, Resolution};
use packed::{PackableSite, relr_candidate};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
#[derive(Clone, Copy)]
pub struct BaseRelativeDynamic<'a> {
    pub preemptible: &'a GlobalSet,
    pub shared: bool,
    pub plt_map: &'a FxHashMap<GlobalId, PltSlotId>,
    pub copies: &'a [CopyRelocation],
}
pub fn canonical_plts(arch: Arch, metadata: Option<&DynamicMetadata>) -> FxHashMap<GlobalId, PltSlotId> {
    match metadata {
        Some(info) if plain_plts(arch) => (info.plt_map.iter())
            .filter(|(global, _)| info.canonical_plts.contains(global))
            .map(|(&global, &slot)| (global, slot))
            .collect(),
        _ => FxHashMap::default(),
    }
}
pub fn plain_plts(arch: Arch) -> bool {
    matches!(
        arch,
        Arch::Ppc32 | Arch::Ppc64 | Arch::Ppc64Be | Arch::X86_64 | Arch::X86 | Arch::S390x | Arch::Sparc64 | Arch::M68k
    ) || arch.is_aarch64()
        || arch.is_loongarch()
        || arch.is_riscv()
        || arch.is_arm()
        || arch.is_sh4()
}
pub fn build_global_flags(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    preemptible: &GlobalSet,
    loader_weak: u8,
    loader_strong_undefs: bool,
    local_weak_tls: bool,
) -> Vec<u8> {
    let ahead_on = bald_parallel_write::prefetch_ahead();
    let globals = &resolution.globals;
    // A global swept into a dropped section is no live relocation's target: its symbol is not read.
    let swept = |g: usize| resolution.gc_dead_globals.get(g / 64).is_some_and(|word| word >> (g % 64) & 1 != 0);
    let classify = |(g, glob): (usize, &bald_resolve_types::Global)| {
        if ahead_on && !swept(g + 12) {
            prefetch_definition(files, &resolution.globals, g);
        }
        let preempt = preemptible.contains(&GlobalId::from_usize_unchecked(g));
        let mut f = 0u8;
        match glob.def {
            Definition::Absolute { .. }
                if resolution.moving_absolute_assigned.binary_search(&GlobalId::from_usize_unchecked(g)).is_ok() =>
            {
                f |= GF_BASE_REL
            }
            Definition::Dynamic { .. } => f |= GF_DYNAMIC,
            Definition::Section(r) => {
                let s = (!swept(g)).then(|| &files[r.file.index()].symbols[r.sym.index()]);
                if !s.is_some_and(|s| s.is_abs()) {
                    f |= GF_BASE_REL;
                }
                if s.is_some_and(|s| s.sym_type() == STT_GNU_IFUNC) && (!preempt || glob.visibility() == 3) {
                    f |= GF_IFUNC;
                }
                if !preempt || glob.visibility() == 3 {
                    f |= GF_RELAXABLE;
                }
            }
            Definition::LinkerDefined
                if absolute_assigned(resolution, g)
                    && resolution
                        .moving_absolute_assigned
                        .binary_search(&GlobalId::from_usize_unchecked(g))
                        .is_err() => {}
            Definition::Common { .. } | Definition::LinkerDefined => {
                f |= GF_BASE_REL;
                if !preempt {
                    f |= GF_RELAXABLE;
                    if matches!(glob.def, Definition::LinkerDefined)
                        && resolution
                            .script_symbol(GlobalId::from_usize_unchecked(g))
                            .is_some_and(|symbol| symbol.sym_type == STT_GNU_IFUNC)
                    {
                        f |= GF_IFUNC;
                    }
                }
            }
            Definition::WeakUndef
                if loader_weak != 0
                    && !(glob.lost_copy == bald_resolve_types::LostCopy::Strong && glob.strong_ref().is_none())
                    && !(local_weak_tls && !preempt && glob.tls & bald_resolve_types::TLS_REFERENCE != 0)
                    && glob.visibility() == 0
                    && (loader_strong_undefs || glob.strong_ref().is_none()) =>
            {
                f |= loader_weak
            }
            Definition::WeakUndef => f |= GF_UNDEFINED_WEAK,
            Definition::Absolute { .. } | Definition::DeferredUndef | Definition::DiscardedCommon { .. } => {}
        }
        if f & GF_DYNAMIC != 0 || preempt {
            f |= GF_INTERPOSABLE;
        }
        f
    };
    if rayon::current_num_threads() == 1 {
        globals.iter().enumerate().map(classify).collect()
    } else {
        par.iter(globals).enumerate().map(classify).collect()
    }
}
#[inline(always)]
fn prefetch_definition(files: &[FileRef], globals: &[bald_resolve_types::Global], g: usize) {
    let definition = |ahead: usize| {
        globals
            .get(g + ahead)?
            .def
            .section()
            .and_then(|reference| Some((files.get(reference.file.index())?, reference)))
    };
    if let Some((object, _)) = definition(24) {
        bald_parallel_write::prefetch_read(&object.symbols);
    }
    if let Some((object, reference)) = definition(12)
        && let Some(symbol) = object.symbols.get(reference.sym.index())
    {
        bald_parallel_write::prefetch_read(symbol);
    }
}
fn absolute_assigned(resolution: &Resolution, global: usize) -> bool {
    let global = GlobalId::from_usize_unchecked(global);
    resolution.absolute_assigned.binary_search(&global).is_ok()
}
pub fn base_relative_global(
    files: &[FileRef],
    resolution: &Resolution,
    dynamic: Option<BaseRelativeDynamic<'_>>,
    gidx: GlobalId,
) -> bool {
    // A preemptible export's address is chosen by the loader (it may be
    // interposed): a symbolic dynamic relocation binds it, never RELATIVE.
    let global = &resolution.globals[gidx.index()];
    let protected_object = global.visibility() == 3
        && global.def.section().is_some_and(|r| {
            let file = &files[r.file.index()];
            let kind = file.symbols[r.sym.index()].sym_type();
            kind == bald_elf_types::STT_OBJECT
                || kind == bald_elf_types::STT_FUNC
                    && matches!(file.e_machine, bald_elf_types::EM_386 | bald_elf_types::EM_X86_64)
        });
    if !protected_object && dynamic.is_some_and(|d| d.preemptible.contains(&gidx)) {
        return false;
    }
    match resolution.globals[gidx.index()].def {
        Definition::Section(r) => !files[r.file.index()].symbols[r.sym.index()].is_abs(),
        Definition::LinkerDefined => {
            !absolute_assigned(resolution, gidx.index())
                || resolution.moving_absolute_assigned.binary_search(&gidx).is_ok()
        }
        Definition::Common { .. } => true,
        Definition::Absolute { .. } => resolution.moving_absolute_assigned.binary_search(&gidx).is_ok(),
        Definition::WeakUndef | Definition::DeferredUndef | Definition::DiscardedCommon { .. } => false,
        // Canonical PLT and COPY addresses are image-relative; GLOB_DAT
        // slots are loader-filled instead. In a shared library an import is
        // never baked in as a canonical address — a 64-bit reference becomes a
        // symbolic dynamic relocation so pointer equality holds process-wide.
        Definition::Dynamic { .. } => dynamic.is_some_and(|d| {
            !d.shared && (d.plt_map.contains_key(&gidx) || d.copies.iter().any(|copy| copy.global == gidx))
        }),
    }
}
/// Does the target slide with the image base? Uses final preemption/PLT/COPY flags.
#[inline]
pub fn base_relative_target_cached(
    obj: &ObjectFile,
    resolution: &Resolution,
    global_flags: &[u8],
    target: InputSymbolId,
) -> bool {
    let i = target.sym.index();
    if i >= obj.symbols.len() {
        return false;
    }
    if i >= obj.first_global {
        let gidx = resolution.file_globals[target.file.index()][i - obj.first_global];
        global_flags[gidx.index()] & GF_BASE_REL != 0
    } else {
        let sym = &obj.symbols[i];
        !sym.is_undef() && !sym.is_abs()
    }
}
/// [`base_relative_target_cached`] for an absolute site of type `rtype`:
/// a [`size_site`] never is, though its symbol may be (the executable's copy
/// or canonical PLT entry of a shared library's symbol). Only such a symbol
/// costs the type test. An x86 IFUNC word with an addend is the `.iplt`
/// stub's address plus it, as in lld: IRELATIVE would call resolver+A.
#[inline(always)]
pub fn base_relative_site(
    obj: &ObjectFile,
    resolution: &Resolution,
    (global_flags, iplt): (&[u8], Option<&bald_layout_types::IpltTable>),
    target: InputSymbolId,
    arch: Arch,
    (rtype, addend): (u32, i64),
) -> bool {
    let i = target.sym.index();
    if i >= obj.symbols.len() || bald_reloc_scan::tp_word(arch, rtype) {
        return false;
    }
    let resolver_word = addend == 0
        && (arch.is_arm()
            || arch.is_aarch64()
            || arch.is_riscv()
            || arch.is_ppc64()
            || matches!(arch, Arch::X86 | Arch::X86_64 | Arch::Ppc64V1));
    let relative = if i >= obj.first_global {
        let gidx = resolution.file_globals[target.file.index()][i - obj.first_global];
        let flags = global_flags[gidx.index()];
        if flags & (GF_IFUNC | GF_BASE_REL) == (GF_IFUNC | GF_BASE_REL)
            && !(arch == Arch::Ppc64V1 && iplt.is_some_and(|table| table.canonical.contains(&GotTarget::global(gidx))))
            && (flags & GF_INTERPOSABLE == 0
                || matches!(arch, Arch::Ppc64 | Arch::Ppc64Be) && flags & GF_RELAXABLE != 0)
            && (resolver_word
                || addend == 0 && iplt.is_some_and(|table| table.resolver_words.contains(&GotTarget::global(gidx))))
        {
            return false;
        }
        flags & GF_BASE_REL != 0
            && (flags & GF_INTERPOSABLE == 0 || flags & GF_DYNAMIC != 0)
            // GNU SHN_ABS expression results keep absolute *data words*,
            // while a GOT slot still holds their moving address.
            && (resolution.absolute_assigned.is_empty() || !absolute_assigned(resolution, gidx.index()))
            && (flags & GF_DYNAMIC == 0 || !loader_type_site(arch, rtype))
    } else {
        let sym = &obj.symbols[i];
        if sym.sym_type() == STT_GNU_IFUNC
            && (resolver_word
                || addend == 0
                    && iplt
                        .is_some_and(|table| table.resolver_words.contains(&GotTarget::local(target.file, target.sym))))
            && !iplt.is_some_and(|table| table.canonical.contains(&GotTarget::local(target.file, target.sym)))
        {
            return false;
        }
        !sym.is_undef() && !sym.is_abs()
    };
    relative || got_address_site(arch, rtype)
}
/// An absolute TLS-IE operand addresses a moving GOT slot, whatever its target.
#[inline]
pub fn got_address_site(arch: Arch, rtype: u32) -> bool {
    (arch == Arch::X86 && rtype == bald_elf_types::R_386_TLS_IE)
        || arch == Arch::S390x && matches!(rtype, bald_elf_s390x::R_390_TLS_IE32 | bald_elf_s390x::R_390_TLS_IE64)
}
/// This image's own non-canonical IFUNC: an address word takes the resolver's
/// answer from an IRELATIVE record, and a GOT reference reuses its `.igot`
/// slot. This keeps function addresses equal across aliases and modules.
#[inline]
pub fn irelative_site(
    obj: &ObjectFile,
    resolution: &Resolution,
    (global_flags, iplt): (&[u8], Option<&bald_layout_types::IpltTable>),
    target: InputSymbolId,
) -> Option<GotTarget> {
    let i = target.sym.index();
    let sym = obj.symbols.get(i)?;
    if i >= obj.first_global {
        let gidx = resolution.file_globals[target.file.index()][i - obj.first_global];
        let flags = global_flags[gidx.index()];
        (flags & GF_IFUNC != 0
            && flags & GF_BASE_REL != 0
            && (flags & GF_INTERPOSABLE == 0
                || obj.e_machine == bald_elf_types::EM_PPC64 && obj.e_flags & 3 == 2 && flags & GF_RELAXABLE != 0)
            && !iplt.is_some_and(|table| table.canonical.contains(&GotTarget::global(gidx))))
        .then(|| GotTarget::global(gidx))
    } else {
        (sym.sym_type() == STT_GNU_IFUNC
            && !sym.is_undef()
            && !iplt.is_some_and(|table| table.canonical.contains(&GotTarget::local(target.file, target.sym))))
        .then(|| GotTarget::local(target.file, target.sym))
    }
}
/// Noncanonical ELFv1 slots hold the descriptor returned by the resolver.
fn ifunc_got_target(
    files: &[FileRef<'_>],
    (flags, iplt): (&[u8], &bald_layout_types::IpltTable),
    target: GotTarget,
) -> bool {
    if iplt.canonical.contains(&target) {
        return false;
    }
    match target {
        GotTarget::Global(id) => flags[id.index()] & (GF_IFUNC | GF_BASE_REL) == (GF_IFUNC | GF_BASE_REL),
        GotTarget::Local(file, symbol) => files[file.index()].symbols[symbol.index()].sym_type() == STT_GNU_IFUNC,
    }
}
/// Ordinary GOT slots that hold a locally evaluated IFUNC resolver result.
#[inline]
pub fn ifunc_got_resolver(
    arch: Arch,
    files: &[FileRef<'_>],
    (flags, iplt): (&[u8], &bald_layout_types::IpltTable),
    target: GotTarget,
) -> bool {
    if arch == Arch::Ppc64V1 {
        return ifunc_got_target(files, (flags, iplt), target);
    }
    arch == Arch::Ppc32
        && iplt.resolver_words.contains(&target)
        && match target {
            GotTarget::Global(id) => flags[id.index()] & GF_IFUNC != 0,
            GotTarget::Local(file, sym) => files[file.index()].symbols[sym.index()].sym_type() == STT_GNU_IFUNC,
        }
}
/// Does a reference to this global bind through the loader: its definition
/// lives in a DSO, or it is a preemptible export of this shared library?
#[inline]
fn is_interposable(resolution: &Resolution, preemptible: &GlobalSet, gidx: GlobalId) -> bool {
    matches!(resolution.globals[gidx.index()].def, Definition::Dynamic { .. }) || preemptible.contains(&gidx)
}
/// The global a relocation target names if references to it must stay
/// loader-mediated (PLT / GLOB_DAT / symbolic reloc).
pub fn interposable_gidx(
    obj: &ObjectFile,
    resolution: &Resolution,
    preemptible: &GlobalSet,
    target: InputSymbolId,
) -> Option<GlobalId> {
    let i = target.sym.index();
    if i < obj.first_global || i >= obj.symbols.len() {
        return None;
    }
    let gidx = resolution.file_globals[target.file.index()][i - obj.first_global];
    is_interposable(resolution, preemptible, gidx).then_some(gidx)
}
/// The global an absolute word names if the loader binds the word by name:
/// an interposable one (`interposable_gidx`), or, in writable data, a weak
/// reference nothing defines that is left to the loader (GF_INTERPOSABLE),
/// such as crtstuff's `_ITM_*` hooks in ppc64 `.toc` words, as lld leaves
/// it (in read-only sections too under `-z notext`, `GF_NOTEXT_WORD`).
/// Non-PIC code's own words stay the link-time zero, and so do all of an
/// x86-64 or RISC-V position-dependent executable's (`weak_words` false), as
/// in GNU ld and LLD 23 (glibc's RISC-V loader would leave such a word 0).
pub fn symbolic_word_gidx(
    obj: &ObjectFile,
    resolution: &Resolution,
    (preemptible, global_flags): (&GlobalSet, &[u8]),
    section: usize,
    target: InputSymbolId,
    weak_words: bool,
) -> Option<GlobalId> {
    let i = target.sym.index();
    if i < obj.first_global || i >= obj.symbols.len() {
        return None;
    }
    let gidx = resolution.file_globals[target.file.index()][i - obj.first_global];
    (global_flags[gidx.index()] & GF_DYNAMIC != 0
        || preemptible.contains(&gidx)
        || global_flags[gidx.index()] & (GF_IFUNC | GF_INTERPOSABLE) == (GF_IFUNC | GF_INTERPOSABLE)
            && !(global_flags[gidx.index()] & GF_RELAXABLE != 0
                && obj.e_machine == bald_elf_types::EM_PPC64
                && obj.e_flags & 3 == 2)
        || weak_words
            && matches!(resolution.globals[gidx.index()].def, Definition::WeakUndef)
            && global_flags[gidx.index()] & GF_INTERPOSABLE != 0
            && (obj.sections[section].sh_flags & SHF_WRITE != 0 || global_flags[gidx.index()] & GF_NOTEXT_WORD != 0))
        .then_some(gidx)
}
/// The size a SIZE relocation reads (`Z`): the definition's `st_size`,
/// what a shared library's `.dynsym` says for its symbols, and 0 for a name
/// with no sized definition (undefined weak, linker-defined, `--defsym`).
/// Output consumers supply deletions; ICF runs before relaxation and does not.
pub fn symbol_size(
    files: &[FileRef],
    obj: &ObjectFile,
    resolution: &Resolution,
    target: InputSymbolId,
    deletions: Option<&Deletions>,
) -> u64 {
    let section_size = |object: &ObjectFile, origin: InputSymbolId| {
        let symbol = &object.symbols[origin.sym.index()];
        match deletions
            .filter(|d| !d.is_empty())
            .and_then(|d| object.sym_real_section(origin.sym.index()).map(|section| (d, section)))
        {
            Some((d, section)) => {
                d.remap_size(InputSectionId::new(origin.file, section), symbol.st_value, symbol.st_size)
            }
            None => symbol.st_size,
        }
    };
    let i = target.sym.index();
    if i < obj.first_global {
        return obj.symbols.get(i).map_or(0, |_| section_size(obj, target));
    }
    let Some(&gidx) = resolution.file_globals[target.file.index()].get(i - obj.first_global) else {
        return 0;
    };
    // A --defsym alias shares its target's address, but its own ELF size
    // is zero. This also keeps ICF's SIZE identities equal to emitted Z + A.
    if resolution.is_defsym_alias(gidx) {
        return 0;
    }
    match resolution.globals[gidx.index()].def {
        Definition::Section(id) => section_size(files[id.file.index()], id),
        Definition::Common { size, .. } => size,
        Definition::Dynamic { source, size, .. } => {
            if source.dso().is_some() {
                size
            } else {
                resolution.discarded_dynamic_sizes.get(&gidx).copied().unwrap_or(size)
            }
        }
        Definition::WeakUndef => resolution.discarded_dynamic_sizes.get(&gidx).copied().unwrap_or(0),
        Definition::LinkerDefined
        | Definition::Absolute { .. }
        | Definition::DeferredUndef
        | Definition::DiscardedCommon { .. } => 0,
    }
}
/// S has already moved with relaxed code. A section symbol's A still names
/// an input offset, so move S+A together; other symbols retain arithmetic A.
#[inline]
pub fn relaxed_addend(object: &ObjectFile, deletions: &Deletions, target: InputSymbolId, addend: i64) -> i64 {
    if !deletions.is_empty()
        && object.symbols[target.sym.index()].sym_type() == STT_SECTION
        && let Some(section) = object.sym_real_section(target.sym.index())
    {
        return deletions.remap_addend(
            InputSectionId::new(target.file, section),
            object.symbols[target.sym.index()].st_value,
            addend,
            0,
        );
    }
    addend
}
/// Whether an absolute site holds its symbol's size, not its address: it
/// never takes a RELATIVE record, and takes a symbolic one of its own type
/// whenever the loader binds the symbol — even to the executable's copy or
/// canonical PLT entry, as in lld (GNU ld writes the copy's size instead).
#[inline(always)]
#[expect(clippy::wildcard_enum_match_arm)]
pub fn size_site(arch: Arch, rtype: u32) -> bool {
    match arch {
        Arch::X86_64 => matches!(rtype, R_X86_64_SIZE32 | R_X86_64_SIZE64),
        Arch::X86 => rtype == R_386_SIZE32,
        _ => false,
    }
}
/// A site the loader fills with a record of its own type, rather than a
/// word relocation: SIZE, x86 PC-relative fields, and the narrow fields of
/// [`bald_reloc_scan::loader_type_word`].
#[inline]
pub fn loader_type_site(arch: Arch, rtype: u32) -> bool {
    size_site(arch, rtype)
        || arch == Arch::X86_64
            && matches!(rtype, bald_elf_types::R_X86_64_32 | R_X86_64_PC32 | bald_elf_types::R_X86_64_PC64)
        || arch == Arch::Ppc32
            && matches!(
                rtype,
                bald_elf_ppc32::R_PPC_ADDR16..=bald_elf_ppc32::R_PPC_ADDR16_HA | bald_elf_ppc32::R_PPC_UADDR16
            )
        || arch == Arch::X86 && rtype == R_386_PC32
        || arch == Arch::S390x && matches!(rtype, bald_elf_s390x::R_390_PC32 | bald_elf_s390x::R_390_PC64)
        || bald_reloc_scan::loader_type_word(arch, rtype)
}
/// The `Z` a SIZE relocation writes in place, or `None` where a symbolic
/// dynamic record of the same type carries it instead: an allocated
/// reference to a symbol a shared library defines, or that this library
/// exports preemptibly (as lld and GNU ld both do).
#[inline(never)]
pub fn size_in_place(
    files: &[FileRef],
    obj: &ObjectFile,
    resolution: &Resolution,
    preemptible: Option<&GlobalSet>,
    deletions: &Deletions,
    alloc: bool,
    target: InputSymbolId,
) -> Option<u64> {
    let loader_bound = alloc
        && preemptible.is_some_and(|preemptible| interposable_gidx(obj, resolution, preemptible, target).is_some());
    (!loader_bound).then(|| symbol_size(files, obj, resolution, target, Some(deletions)))
}
pub fn got_target(obj: &ObjectFile, resolution: &Resolution, target: InputSymbolId) -> Result<GotTarget> {
    let i = target.sym.index();
    if i >= obj.symbols.len() {
        bail!("{}: relocation references bad symbol index {i}", obj.name);
    }
    Ok(target_of(
        (i >= obj.first_global).then(|| resolution.file_globals[target.file.index()][i - obj.first_global]),
        target,
    ))
}

/// The exact layout state needed to discover RELR relocation sites.
#[derive(Clone, Copy)]
pub struct RelrLayout<'view, 'link> {
    pub outsecs: &'view [OutputSection],
    pub placements: &'view [&'link mut [Placement]],
    pub got: &'view bald_got_types::GotTable,
    pub got_addr: u64,
    pub iplt: &'view bald_layout_types::IpltTable,
    pub abs64_sites: &'view [Vec<SectionRelocationId>],
    pub global_flags: &'view [u8],
    pub glob_dat: &'view [GlobalId],
    pub pie: bool,
    pub unaligned_words: bool,
    pub lld: bool,
    pub arch: Arch,
    /// The RELR entry size: 8 for ELFCLASS64, 4 for ELFCLASS32.
    pub entry_size: EntrySize,
    pub memtag: Option<&'view bald_aarch64_memtag::relocations::Tags>,
    pub deletions: &'view Deletions,
}

/// Width check after mode-specific typed relocations are accounted for.
#[inline]
pub fn relr_word_site(arch: Arch, rtype: u32) -> bool {
    (rtype != bald_elf_types::R_X86_64_32 || arch != Arch::X86_64)
        && (arch != Arch::Sparc64 || !bald_elf_arch_dynamic::typed_relative_site(arch, true, rtype))
}

/// How the dynamic writer represents a base-relative input relocation.
#[derive(PartialEq, Eq)]
pub enum RelativeRecord {
    Typed,
    Unaligned,
    Ordinary,
    Packed,
}

#[inline]
pub fn relative_record(
    arch: Arch,
    lld: bool,
    rtype: u32,
    (output, natural): (&OutputSection, u64),
    (offset, address): (u64, u64),
    pack: bool,
) -> RelativeRecord {
    if bald_elf_arch_dynamic::typed_relative_site(arch, lld, rtype) {
        RelativeRecord::Typed
    } else if unaligned_dynamic_word(arch, lld, address) {
        RelativeRecord::Unaligned
    } else if pack && relr_word_site(arch, rtype) && relr_input_packable(output, natural, offset | address) {
        RelativeRecord::Packed
    } else {
        RelativeRecord::Ordinary
    }
}

/// GNU loaders require bytewise stores for misaligned SPARC/PowerPC words;
/// LLD mode keeps them on sparc64, whose glibc traps on the aligned forms.
#[inline]
pub fn unaligned_dynamic_word(arch: Arch, lld: bool, address: u64) -> bool {
    (!lld || arch == Arch::Sparc64)
        && matches!(arch, Arch::Sparc64 | Arch::Ppc32 | Arch::Ppc64 | Arch::Ppc64Be | Arch::Ppc64V1)
        && !address.is_multiple_of(arch.word_size())
}

/// RELR requires an even input placement guarantee and even relocation coordinates.
#[inline]
pub fn relr_packable(align: u64, address: u64) -> bool {
    align >= 2 && address & 1 == 0
}
/// Callers combine remapped input offset and final address for parity.
#[inline]
pub fn relr_input_packable(output: &OutputSection, align: u64, offsets: u64) -> bool {
    relr_packable(relr_input_alignment(output, align), offsets)
}
/// The input alignment guaranteed after script placement.
#[inline]
pub fn relr_input_alignment(output: &OutputSection, natural: u64) -> u64 {
    output.script_input_policy.subalign().unwrap_or(natural)
}
/// Whether relaxation changes the split between ordinary and packed
/// relative relocations. Only such a change invalidates a reused dynamic
/// shape; the usual code rebinning can keep its relocation scan and tables.
pub fn relr_packability_changed(
    files: &[FileRef],
    sites: &[Vec<SectionRelocationId>],
    deletions: &Deletions,
) -> Result<bool> {
    // Missing file rows are not evidence that relaxation preserved the
    // packed set. Request a fresh scan instead of truncating the comparison.
    if files.len() != sites.len() {
        return Ok(true);
    }
    for (file_index, (object, sites)) in files.iter().zip(sites).enumerate() {
        for site in sites {
            let section = site.section();
            let id = InputSectionId::new(FileId::from_usize_unchecked(file_index), section);
            let Some(deleted) = deletions.section(id) else {
                continue;
            };
            let offset = object.relas_for(section.index())?.at(site.relocation().index()).r_offset;
            let align = object.sections[section.index()].sh_addralign;
            if relr_packable(align, offset) != relr_packable(align, deleted.remap(offset.into()).get()) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
/// Encoded `.relr.dyn` entries, each a `word`-byte value.
pub fn relr_words(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    layout: &bald_layout_types::Layout,
    entry_size: EntrySize,
) -> Result<Vec<u64>> {
    let Some(dynamic) = &layout.dynamic.info else {
        bail!("internal error: RELR sizing without dynamic sections");
    };
    relr_words_of(
        par,
        files,
        resolution,
        RelrLayout {
            outsecs: &layout.sections.outsecs,
            placements: &layout.sections.placements,
            got: &layout.synthetic.got,
            got_addr: layout.synthetic.got_addr,
            iplt: &layout.synthetic.iplt,
            abs64_sites: &layout.relocations.abs64_sites,
            global_flags: &layout.relocations.global_flags,
            glob_dat: &dynamic.metadata.glob_dat,
            pie: layout.image.pie,
            lld: layout.target.lld,
            unaligned_words: unaligned_dynamic_word(layout.target.arch, layout.target.lld, 1),
            arch: layout.target.arch,
            entry_size,
            memtag: dynamic.layout.memtag_globals.as_ref().map(|state| &state.tags),
            deletions: &layout.relocations.deletions,
        },
    )
}
/// Encoded `.relr.dyn` entries from the parts of a layout RELR reads, which
/// exist before symbol values do.
pub fn relr_words_of(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    layout: RelrLayout<'_, '_>,
) -> Result<Vec<u64>> {
    let size =
        if layout.entry_size.bytes() == 4 { bald_elf_relr::WordSize::Four } else { bald_elf_relr::WordSize::Eight };
    let mut addresses = relr_addresses(par, files, resolution, layout)?;
    Ok(bald_elf_relr::encode(&mut addresses, size))
}
// Keep the section test outside the per-site loop in the dense walk.
#[inline]
fn relr_section<const CAPPED: bool>(output: &OutputSection, natural: u64) -> bool {
    (if CAPPED { relr_input_alignment(output, natural) } else { natural }) >= 2
}

#[inline]
fn relr_coordinates(pack: bool, offset: u64, address: u64, address_mask: u64) -> bool {
    pack && offset & 1 == 0 && address & address_mask == 0
}

// Only an eligible word can enter a file's RELR list. A typed PowerPC
// field stays in RELA even when it is word-aligned.
mod packed {
    use super::{Arch, relr_coordinates, relr_word_site};

    pub(super) struct PackableSite(u64);

    #[inline]
    pub(super) fn relr_candidate(
        arch: Arch,
        lld: bool,
        rtype: u32,
        tagged: bool,
        (pack, base, offset, mask): (bool, u64, u64, u64),
    ) -> Option<PackableSite> {
        let address = base + offset;
        (!tagged
            && relr_coordinates(pack, offset, address, mask)
            && relr_word_site(arch, rtype)
            && (lld || !bald_elf_arch_dynamic::typed_relative_site(arch, lld, rtype)))
        .then_some(PackableSite(address))
    }

    #[derive(Default)]
    pub(super) struct Sites(Vec<u64>);
    impl Sites {
        #[inline]
        pub(super) fn push(&mut self, site: Option<PackableSite>) {
            if let Some(PackableSite(address)) = site {
                self.0.push(address);
            }
        }

        pub(super) fn finish(self) -> Vec<u64> {
            self.0
        }
    }
}

// Select the deletion-aware loop once per link. Ordinary RELR tables can
// contain millions of sites and must not probe the empty map at each one.
fn relr_input_addresses<const RELAXED: bool, const CAPPED: bool, const TAGGED: bool>(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    layout: RelrLayout<'_, '_>,
    tags: &bald_aarch64_memtag::relocations::Tags,
) -> Result<Vec<u64>> {
    let address_mask = if layout.unaligned_words { layout.entry_size.bytes() - 1 } else { 1 };
    let per_file = par
        .iter(files)
        .enumerate()
        .map(|(fi, obj)| -> Result<Vec<u64>> {
            // Sparse objects keep the direct walk: grouping single-site
            // sections costs more than the metadata lookups it can save.
            if layout.abs64_sites[fi].len() <= obj.sections.len() {
                return relr_sparse_addresses::<RELAXED, CAPPED, TAGGED>(
                    fi,
                    files,
                    resolution,
                    layout,
                    tags,
                    address_mask,
                );
            }
            let mut addrs = packed::Sites::default();
            // Sites are in section order. Resolve each section's metadata once,
            // including the rare script alignment and legacy-array permutation.
            for run in layout.abs64_sites[fi].chunk_by(|a, b| a.section() == b.section()) {
                let section = run[0].section();
                let shndx = section.index();
                let pl = &layout.placements[fi][shndx];
                if pl.out_sec == bald_layout_placement::EH_FRAME_SEC {
                    continue;
                }
                let osec = &layout.outsecs[pl.out_sec.output_index()];
                let relas = obj.relas_for(shndx)?;
                let natural = obj.sections[shndx].sh_addralign;
                let pack = relr_section::<CAPPED>(osec, natural);
                let legacy = if matches!(osec.name.as_ref(), b".init_array" | b".fini_array") {
                    bald_layout_placement::legacy::Array::for_section(obj, section, osec, layout.lld)?
                } else {
                    None
                };
                let deleted = if RELAXED {
                    layout.deletions.section(InputSectionId::new(FileId::from_usize_unchecked(fi), section))
                } else {
                    None
                };
                let base = osec.addr + pl.offset;
                for site in run {
                    let rela = &relas.at(site.relocation().index());
                    let offset = deleted.map_or(rela.r_offset, |deleted| deleted.remap(rela.r_offset.into()).get());
                    let offset = legacy.as_ref().map_or(offset, |array| array.offset(offset));
                    let coordinates = (pack, base, offset, address_mask);
                    addrs.push(relr_site::<TAGGED>(fi, files, resolution, layout, tags, rela, coordinates));
                }
            }
            Ok(addrs.finish())
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(per_file.concat())
}
// Tagged globals keep their RELA records.
#[inline(always)]
fn relr_site<const TAGGED: bool>(
    fi: usize,
    files: &[FileRef],
    resolution: &Resolution,
    layout: RelrLayout<'_, '_>,
    tags: &bald_aarch64_memtag::relocations::Tags,
    rela: &bald_elf_abi::Rela,
    coordinates: (bool, u64, u64, u64),
) -> Option<PackableSite> {
    let (rtype, target) =
        (rela.rtype(), InputSymbolId::new(FileId::from_usize_unchecked(fi), SymbolId::from_u32(rela.sym())));
    let tagged = TAGGED && tags.size(files, resolution, target).is_some();
    let site = relr_candidate(layout.arch, layout.lld, rtype, tagged, coordinates)?;
    let flags = (layout.global_flags, Some(layout.iplt));
    let reference = (rtype, rela.r_addend);
    base_relative_site(files[fi], resolution, flags, target, layout.arch, reference).then_some(site)
}
// A direct scan for objects with few relocation sites per input section.
fn relr_sparse_addresses<const RELAXED: bool, const CAPPED: bool, const TAGGED: bool>(
    fi: usize,
    files: &[FileRef],
    resolution: &Resolution,
    layout: RelrLayout<'_, '_>,
    tags: &bald_aarch64_memtag::relocations::Tags,
    address_mask: u64,
) -> Result<Vec<u64>> {
    let obj = &files[fi];
    let mut addrs = packed::Sites::default();
    for site in &layout.abs64_sites[fi] {
        let section = site.section();
        let shndx = section.index();
        let pl = &layout.placements[fi][shndx];
        if pl.out_sec == bald_layout_placement::EH_FRAME_SEC {
            continue;
        }
        let output = &layout.outsecs[pl.out_sec.output_index()];
        let rela = &obj.relas_for(shndx)?.at(site.relocation().index());
        let natural = obj.sections[shndx].sh_addralign;
        let pack = relr_section::<CAPPED>(output, natural);
        let offset = if RELAXED {
            let id = InputSectionId::new(FileId::from_usize_unchecked(fi), section);
            layout.deletions.remap(id, rela.r_offset.into()).get()
        } else {
            rela.r_offset
        };
        let offset = if matches!(output.name.as_ref(), b".init_array" | b".fini_array") {
            bald_layout_placement::legacy::offset(obj, section, output, offset, layout.lld)?
        } else {
            offset
        };
        let coordinates = (pack, output.addr + pl.offset, offset, address_mask);
        addrs.push(relr_site::<TAGGED>(fi, files, resolution, layout, tags, rela, coordinates));
    }
    Ok(addrs.finish())
}
// Only a slot with no addend can hold an IFUNC resolver.
#[inline]
fn relr_got_site(
    slot: Option<AddressEntry>,
    (base, offset): (u64, u64),
    resolver: impl FnOnce(GotTarget) -> bool,
    packable: impl FnOnce(GotTarget) -> bool,
) -> Option<u64> {
    let AddressEntry { target, addend } = slot?;
    if addend == 0 && resolver(target) {
        return None;
    }
    packable(target).then_some(base + offset)
}
/// Sorted R_*_RELATIVE site addresses shared by RELR sizing and writing.
fn relr_addresses(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    layout: RelrLayout<'_, '_>,
) -> Result<Vec<u64>> {
    let empty = bald_aarch64_memtag::relocations::Tags::default();
    let tags = layout.memtag.unwrap_or(&empty);
    let mut addrs = if !layout.pie {
        Vec::new()
    } else {
        let capped = layout.outsecs.iter().any(|section| section.script_input_policy.subalign().is_some());
        match (layout.deletions.is_empty(), capped, tags.is_empty()) {
            (true, false, true) => relr_input_addresses::<false, false, false>(par, files, resolution, layout, tags)?,
            (true, true, true) => relr_input_addresses::<false, true, false>(par, files, resolution, layout, tags)?,
            (false, false, true) => relr_input_addresses::<true, false, false>(par, files, resolution, layout, tags)?,
            (false, true, true) => relr_input_addresses::<true, true, false>(par, files, resolution, layout, tags)?,
            (true, false, false) => relr_input_addresses::<false, false, true>(par, files, resolution, layout, tags)?,
            (true, true, false) => relr_input_addresses::<false, true, true>(par, files, resolution, layout, tags)?,
            (false, false, false) => relr_input_addresses::<true, false, true>(par, files, resolution, layout, tags)?,
            (false, true, false) => relr_input_addresses::<true, true, true>(par, files, resolution, layout, tags)?,
        }
    };
    // GOT address slots holding base-relative addresses (any PIC output).
    let glob_dat = GlobalSet::from_slice(layout.glob_dat, layout.global_flags.len());
    let resolver = |target| ifunc_got_resolver(layout.arch, files, (layout.global_flags, layout.iplt), target);
    let packable = |target| match target {
        GotTarget::Global(gidx) => {
            layout.global_flags[gidx.index()] & GF_BASE_REL != 0
                && !glob_dat.contains(&gidx)
                && tags.global_size(files, resolution, gidx).is_none()
        }
        GotTarget::Local(f, sidx) => {
            let sym = &files[f.index()].symbols[sidx.index()];
            !sym.is_abs() && !sym.is_undef() && tags.size(files, resolution, InputSymbolId::new(f, sidx)).is_none()
        }
    };
    for &(entry, goff) in &layout.got.entries {
        let slot = layout.got.address_slot(entry);
        if let Some(address) = relr_got_site(slot, (layout.got_addr, goff), resolver, packable) {
            addrs.push(address);
        }
    }
    par.sort_unstable(&mut addrs);
    Ok(addrs)
}
/// The dynamic symbol a GOT slot's record names: the target's, when the
/// loader binds it (an import, a preemptible export or a loader-bound weak
/// reference). Use the scan's flags so sizing, relaxation and emission agree.
pub fn got_target_dynsym(target: GotTarget, global_flags: &[u8], dynsym_map: &DynsymMap) -> Option<DynamicSymbolId> {
    let GotTarget::Global(global_index) = target else {
        return None;
    };
    let loader_bound = global_flags[global_index.index()] & GF_INTERPOSABLE != 0;
    loader_bound.then(|| dynsym_map.index(global_index))
}
pub fn got_target_value(target: GotTarget, resolution: &Resolution, values: &[&[SymbolValue]]) -> u64 {
    match target {
        GotTarget::Global(global_index) => resolution.values.get(global_index).resolved_value(),
        GotTarget::Local(file, symbol) => values[file.index()][symbol.index()].resolved_value(),
    }
}
/// Whether an undefined reference the user chose to ignore
/// (`--unresolved-symbols`, `--noinhibit-exec`) stays a dynamic import, so
/// that the loader binds it or reports it. GNU ld resolves it to 0 outside
/// RISC-V, which can only crash; Bald imports it wherever a loader runs.
pub fn imports_ignored_strong(shared: bool, lld: bool, loader: bool) -> bool {
    shared || lld || loader
}

#[cfg(test)]
mod packing {
    include!("../tests/packing/check.rs");
}
