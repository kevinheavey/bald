//! Relocation classification shared by layout and output: GOTPCREL/TLS relaxation,
//! preemptibility, GOT/IPLT/import demands, and consistent counting/application.
//! Per-target scan dispatch lives in `bald-layout-dyn-scan`.
pub mod memtag;
use anyhow::{Result, bail};
use bald_elf_types::{
    Arch, R_386_PC32, R_386_SIZE32, R_X86_64_PC32, R_X86_64_SIZE32, R_X86_64_SIZE64, SHF_WRITE, STT_GNU_IFUNC,
    STT_SECTION,
};
use bald_got_key::GotTarget;
use bald_input_types::{
    DynamicSymbolId, FileId, FileRef, GlobalId, InputSectionId, InputSymbolId, ObjectFile, SectionRelocationId,
    SymbolValue,
};
use bald_layout_merge_types::{FragMap, OutputSection};
use bald_layout_placement::{Deletions, Placement};
use bald_layout_types::{CopyRelocation, DynamicMetadata, DynsymMap, GlobalSet, PltSlotId};
use bald_reloc_scan::{
    GF_BASE_REL, GF_DYNAMIC, GF_IFUNC, GF_INTERPOSABLE, GF_NOTEXT_WORD, GF_RELAXABLE, GF_UNDEFINED_WEAK, target_of,
};
use bald_resolve_types::{Definition, Global, LostCopy, Resolution};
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
        Arch::Ppc32
            | Arch::Ppc64
            | Arch::Ppc64Be
            | Arch::X86_64
            | Arch::X86
            | Arch::X32
            | Arch::S390x
            | Arch::Sparc64
            | Arch::M68k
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
    (local_weak_tls, defsym_immediates): (bool, bool),
) -> Vec<u8> {
    let ahead_on = bald_parallel_write::prefetch_ahead();
    let globals = &resolution.globals;
    let weak = WeakPolicy { loader_weak, loader_strong_undefs, local_weak_tls };
    let policy = FlagPolicy { files, resolution, weak, defsym_immediates };
    let classify = |(g, glob): (usize, &Global)| {
        if ahead_on && !swept(resolution, g + 12) {
            prefetch_definition(files, &resolution.globals, g);
        }
        let id = GlobalId::from_usize_unchecked(g);
        let preempt = preemptible.contains(&id);
        global_flags_of(&policy, (id, glob), preempt)
    };
    if rayon::current_num_threads() == 1 {
        globals.iter().enumerate().map(classify).collect()
    } else {
        par.iter(globals).enumerate().map(classify).collect()
    }
}
/// What decides the flags of globals, besides the global itself.
struct FlagPolicy<'a, 'link> {
    files: &'a [FileRef<'a>],
    resolution: &'a Resolution<'link>,
    weak: WeakPolicy,
    defsym_immediates: bool,
}
/// Which weak names without a definition are left to the loader, and with which flags.
struct WeakPolicy {
    loader_weak: u8,
    loader_strong_undefs: bool,
    local_weak_tls: bool,
}
/// Whether a global was swept into a dropped section. It is no live relocation's target, so its symbol is not read.
#[inline(always)]
fn swept(resolution: &Resolution, global: usize) -> bool {
    match resolution.gc_dead_globals.get(global / 64) {
        Some(&word) => word >> (global % 64) & 1 != 0,
        None => false,
    }
}
/// The flags of one global. `preempt`: it is a preemptible export.
#[inline(always)]
fn global_flags_of(policy: &FlagPolicy<'_, '_>, global: (GlobalId, &Global), preempt: bool) -> u8 {
    if preempt {
        definition_flags(policy, global, true) | GF_INTERPOSABLE
    } else {
        definition_flags(policy, global, false)
    }
}
#[inline(always)]
fn definition_flags(policy: &FlagPolicy<'_, '_>, (id, global): (GlobalId, &Global), preempt: bool) -> u8 {
    match global.def {
        Definition::Dynamic { .. } => GF_DYNAMIC | GF_INTERPOSABLE,
        Definition::Section(origin) => {
            section_flags(policy.files, policy.resolution, id, origin, !preempt || global.visibility() == 3)
        }
        Definition::Common { .. } if preempt => GF_BASE_REL,
        Definition::Common { .. } => GF_BASE_REL | GF_RELAXABLE,
        Definition::LinkerDefined => linker_defined_flags(policy.resolution, id, policy.defsym_immediates, preempt),
        Definition::Absolute { .. } => constant_flags(policy.resolution, id, policy.defsym_immediates && !preempt),
        Definition::WeakUndef => undefined_weak_flags(global, &policy.weak, preempt),
        Definition::DeferredUndef | Definition::DiscardedCommon { .. } => 0,
    }
}
/// `bound_here`: this image's own references reach this definition.
#[inline(always)]
fn section_flags(
    files: &[FileRef],
    resolution: &Resolution,
    id: GlobalId,
    origin: InputSymbolId,
    bound_here: bool,
) -> u8 {
    if swept(resolution, id.index()) {
        return if bound_here { GF_BASE_REL | GF_RELAXABLE } else { GF_BASE_REL };
    }
    let symbol = &files[origin.file.index()].symbols[origin.sym.index()];
    let moves = if symbol.is_abs() { 0 } else { GF_BASE_REL };
    if !bound_here {
        return moves;
    }
    if symbol.sym_type() == STT_GNU_IFUNC { moves | GF_RELAXABLE | GF_IFUNC } else { moves | GF_RELAXABLE }
}
/// In a GNU-mode x86-64 executable that does not move, a `--defsym` or
/// script constant is absolute as an object's SHN_ABS symbol is: GNU ld
/// relaxes a GOT load of it to an immediate. In PIC output GNU ld moves it
/// with the image instead.
#[inline(always)]
fn constant_flags(resolution: &Resolution, id: GlobalId, immediate: bool) -> u8 {
    if resolution.moving_absolute_assigned.binary_search(&id).is_ok() {
        GF_BASE_REL
    } else if immediate {
        GF_RELAXABLE
    } else {
        0
    }
}
#[inline(always)]
fn linker_defined_flags(resolution: &Resolution, id: GlobalId, defsym_immediates: bool, preempt: bool) -> u8 {
    if absolute_assigned(resolution, id.index()) && resolution.moving_absolute_assigned.binary_search(&id).is_err() {
        return if defsym_immediates && !preempt { GF_RELAXABLE } else { 0 };
    }
    if preempt {
        return GF_BASE_REL;
    }
    match resolution.script_symbol(id) {
        Some(symbol) if symbol.sym_type == STT_GNU_IFUNC => GF_BASE_REL | GF_RELAXABLE | GF_IFUNC,
        Some(_) | None => GF_BASE_REL | GF_RELAXABLE,
    }
}
#[inline(always)]
fn undefined_weak_flags(global: &Global, policy: &WeakPolicy, preempt: bool) -> u8 {
    let lost = global.lost_copy == LostCopy::Strong && global.strong_ref().is_none();
    let local_tls = policy.local_weak_tls && !preempt && global.tls & bald_resolve_types::TLS_REFERENCE != 0;
    if policy.loader_weak != 0
        && !lost
        && !local_tls
        && global.visibility() == 0
        && (policy.loader_strong_undefs || global.strong_ref().is_none())
    {
        policy.loader_weak
    } else {
        GF_UNDEFINED_WEAK
    }
}
#[inline(always)]
fn prefetch_definition(files: &[FileRef], globals: &[Global], g: usize) {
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
    (global_flags, iplt): (&[u8], Option<&bald_iplt_table::IpltTable>),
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
            || matches!(arch, Arch::X86 | Arch::X86_64 | Arch::X32 | Arch::Ppc64V1));
    match file_global(obj, resolution, target) {
        Some(gidx) => relative_global_word(
            resolution,
            (global_flags[gidx.index()], iplt),
            gidx,
            (arch, rtype),
            (addend, resolver_word),
        ),
        None => relative_local_word(obj, iplt, target, (arch, rtype), (addend, resolver_word)),
    }
}
/// The global that a symbol of a file names, if it is not a local symbol.
#[inline(always)]
fn file_global(obj: &ObjectFile, resolution: &Resolution, target: InputSymbolId) -> Option<GlobalId> {
    let i = target.sym.index();
    if i < obj.first_global {
        return None;
    }
    Some(resolution.file_globals[target.file.index()][i - obj.first_global])
}
/// Whether the stub of an IFUNC is its address.
#[inline(always)]
fn canonical_ifunc(iplt: Option<&bald_iplt_table::IpltTable>, target: GotTarget) -> bool {
    match iplt {
        Some(table) => table.canonical.contains(&target),
        None => false,
    }
}
/// Whether words that name an exported local IFUNC take the resolver's answer.
#[inline(always)]
fn answered_word(iplt: Option<&bald_iplt_table::IpltTable>, target: GotTarget) -> bool {
    match iplt {
        Some(table) => table.resolver_words.contains(&target),
        None => false,
    }
}
#[inline(always)]
fn relative_global_word(
    resolution: &Resolution,
    (flags, iplt): (u8, Option<&bald_iplt_table::IpltTable>),
    gidx: GlobalId,
    (arch, rtype): (Arch, u32),
    (addend, resolver_word): (i64, bool),
) -> bool {
    if flags & GF_BASE_REL == 0 {
        return got_address_site(arch, rtype);
    }
    let own_ifunc = flags & GF_IFUNC != 0
        && (flags & GF_INTERPOSABLE == 0 || matches!(arch, Arch::Ppc64 | Arch::Ppc64Be) && flags & GF_RELAXABLE != 0);
    if own_ifunc && takes_answer(arch, iplt, gidx, (addend, resolver_word)) {
        return false;
    }
    let moves = (flags & GF_INTERPOSABLE == 0 || flags & GF_DYNAMIC != 0)
        && (flags & GF_DYNAMIC == 0 || !loader_type_site(arch, rtype));
    if !moves {
        return got_address_site(arch, rtype);
    }
    if fixed_word(resolution, gidx) { got_address_site(arch, rtype) } else { true }
}
/// Whether a word that names this image's own IFUNC takes the resolver's answer.
#[inline(always)]
fn takes_answer(
    arch: Arch,
    iplt: Option<&bald_iplt_table::IpltTable>,
    gidx: GlobalId,
    (addend, resolver_word): (i64, bool),
) -> bool {
    let name = GotTarget::global(gidx);
    if arch == Arch::Ppc64V1 && canonical_ifunc(iplt, name) {
        return false;
    }
    resolver_word || addend == 0 && answered_word(iplt, name)
}
/// GNU SHN_ABS expression results keep absolute *data words*, while a GOT slot still holds their moving address.
#[inline(always)]
fn fixed_word(resolution: &Resolution, gidx: GlobalId) -> bool {
    !resolution.absolute_assigned.is_empty() && absolute_assigned(resolution, gidx.index())
}
#[inline(always)]
fn relative_local_word(
    obj: &ObjectFile,
    iplt: Option<&bald_iplt_table::IpltTable>,
    target: InputSymbolId,
    (arch, rtype): (Arch, u32),
    (addend, resolver_word): (i64, bool),
) -> bool {
    let sym = &obj.symbols[target.sym.index()];
    let name = GotTarget::local(target.file, target.sym);
    if sym.sym_type() == STT_GNU_IFUNC
        && (resolver_word || addend == 0 && answered_word(iplt, name))
        && !canonical_ifunc(iplt, name)
    {
        return false;
    }
    !sym.is_undef() && !sym.is_abs() || got_address_site(arch, rtype)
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
    (global_flags, iplt): (&[u8], Option<&bald_iplt_table::IpltTable>),
    target: InputSymbolId,
) -> Option<GotTarget> {
    if target.sym.index() >= obj.symbols.len() {
        return None;
    }
    match file_global(obj, resolution, target) {
        Some(gidx) => irelative_global(obj, (global_flags[gidx.index()], iplt), gidx),
        None => irelative_local(obj, iplt, target),
    }
}
#[inline(always)]
fn irelative_global(
    obj: &ObjectFile,
    (flags, iplt): (u8, Option<&bald_iplt_table::IpltTable>),
    gidx: GlobalId,
) -> Option<GotTarget> {
    let own_ifunc = flags & GF_IFUNC != 0
        && flags & GF_BASE_REL != 0
        && (flags & GF_INTERPOSABLE == 0
            || obj.e_machine == bald_elf_types::EM_PPC64 && obj.e_flags & 3 == 2 && flags & GF_RELAXABLE != 0);
    let name = GotTarget::global(gidx);
    if own_ifunc && !canonical_ifunc(iplt, name) { Some(name) } else { None }
}
#[inline(always)]
fn irelative_local(
    obj: &ObjectFile,
    iplt: Option<&bald_iplt_table::IpltTable>,
    target: InputSymbolId,
) -> Option<GotTarget> {
    let sym = &obj.symbols[target.sym.index()];
    let name = GotTarget::local(target.file, target.sym);
    let own_ifunc = sym.sym_type() == STT_GNU_IFUNC && !sym.is_undef();
    if own_ifunc && !canonical_ifunc(iplt, name) { Some(name) } else { None }
}
/// Noncanonical ELFv1 slots hold the descriptor returned by the resolver.
fn ifunc_got_target(
    files: &[FileRef<'_>],
    (flags, iplt): (&[u8], &bald_iplt_table::IpltTable),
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
    (flags, iplt): (&[u8], &bald_iplt_table::IpltTable),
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
    if target.sym.index() < obj.first_global || target.sym.index() >= obj.symbols.len() {
        return None;
    }
    let gidx = file_global(obj, resolution, target)?;
    let flags = global_flags[gidx.index()];
    if named_word(obj, (preemptible, flags), gidx)
        || weak_words && undefined_weak_word(obj, resolution, section, flags, gidx)
    {
        Some(gidx)
    } else {
        None
    }
}
/// Whether the loader finds the definition that a word names.
#[inline(always)]
fn named_word(obj: &ObjectFile, (preemptible, flags): (&GlobalSet, u8), gidx: GlobalId) -> bool {
    flags & GF_DYNAMIC != 0 || preemptible.contains(&gidx) || exported_ifunc(obj, flags)
}
/// An IFUNC of this image that the loader resolves by name.
#[inline(always)]
fn exported_ifunc(obj: &ObjectFile, flags: u8) -> bool {
    flags & (GF_IFUNC | GF_INTERPOSABLE) == (GF_IFUNC | GF_INTERPOSABLE)
        && !(flags & GF_RELAXABLE != 0 && obj.e_machine == bald_elf_types::EM_PPC64 && obj.e_flags & 3 == 2)
}
#[inline(always)]
fn undefined_weak_word(obj: &ObjectFile, resolution: &Resolution, section: usize, flags: u8, gidx: GlobalId) -> bool {
    let left_open =
        matches!(resolution.globals[gidx.index()].def, Definition::WeakUndef) && flags & GF_INTERPOSABLE != 0;
    left_open && (flags & GF_NOTEXT_WORD != 0 || obj.sections[section].sh_flags & SHF_WRITE != 0)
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
        Arch::X86_64 | Arch::X32 => matches!(rtype, R_X86_64_SIZE32 | R_X86_64_SIZE64),
        Arch::X86 => rtype == R_386_SIZE32,
        _ => false,
    }
}
/// A site the loader fills with a record of its own type, rather than a
/// word relocation: SIZE, x86 PC-relative fields, and the narrow fields of
/// [`bald_reloc_scan::loader_type_word`].
#[inline]
pub fn loader_type_site(arch: Arch, rtype: u32) -> bool {
    // The pointer word itself.
    if arch == Arch::X32 && rtype == bald_elf_types::R_X86_64_32 {
        return false;
    }
    size_site(arch, rtype)
        || arch.is_x86_64()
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

/// Width check after mode-specific typed relocations are accounted for.
#[inline]
pub fn relr_word_site(arch: Arch, rtype: u32) -> bool {
    (rtype != bald_elf_types::R_X86_64_32 || arch != Arch::X86_64)
        && !bald_elf_arch_dynamic::typed_relative_site(arch, true, rtype)
}

/// How the dynamic writer represents a base-relative input relocation.
#[derive(PartialEq, Eq)]
pub enum RelativeRecord {
    Typed,
    Wide,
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
        // A wide x32 field cannot go into the ELF32 RELATIVE prefix or RELR.
        if arch == Arch::X32 { RelativeRecord::Wide } else { RelativeRecord::Typed }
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
/// The input alignment guaranteed after script placement. A SUBALIGN that only
/// layout knows guarantees none: the word could be packable when the records are
/// counted, and at an odd address once the tables have their sizes.
#[inline]
pub fn relr_input_alignment(output: &OutputSection, natural: u64) -> u64 {
    let policy = output.script_input_policy;
    if policy.late_subalign() { 1 } else { policy.subalign().unwrap_or(natural) }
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
/// What a GOT slot for a section symbol plus `addend` holds, where the section's
/// strings or constants were merged: each piece has its own place, so the
/// address is not the symbol's plus the addend.
pub fn merged_got_value(
    files: &[FileRef<'_>],
    placements: &[&mut [Placement]],
    (merge, outsecs): (&[FragMap<'_>], &[OutputSection]),
    (target, addend): (GotTarget, i64),
) -> Result<Option<u64>> {
    let GotTarget::Local(file, symbol) = target else { return Ok(None) };
    let object = files[file.index()];
    let input = &object.symbols[symbol.index()];
    let Some(section) = object.sym_real_section(symbol.index()).filter(|_| addend != 0) else { return Ok(None) };
    let placement = &placements[file.index()][section.index()];
    if input.sym_type() != bald_elf_types::STT_SECTION || placement.out_sec != bald_layout_placement::MERGE_SEC {
        return Ok(None);
    }
    let mapped = merge[placement.merge_map().index()].map_addr(outsecs, input.st_value.wrapping_add_signed(addend));
    mapped.map(Some).map_err(|error| anyhow::anyhow!("{}: {error}", object.name))
}
/// Whether an undefined reference the user chose to ignore
/// (`--unresolved-symbols`, `--noinhibit-exec`) stays a dynamic import, so
/// that the loader binds it or reports it. GNU ld resolves it to 0 outside
/// RISC-V, which can only crash; Bald imports it wherever a loader runs.
pub fn imports_ignored_strong(shared: bool, lld: bool, loader: bool) -> bool {
    shared || lld || loader
}
