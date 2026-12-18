#![forbid(unsafe_code)]

use bald_got_types::GotTarget;

use bald_par::{Par, ParIteratorExt};
use rayon::prelude::*;
use rustc_hash::FxHashSet;

use bald_args_common::Temporaries;
use bald_elf_abi::Sym;
use bald_elf_abi::labels::assembler_local;
use bald_elf_types::{SHN_ABS, STT_FILE, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE, STT_SECTION, STT_TLS, plain_binding};
use bald_input_storage::LinkStorage;
use bald_input_types::symbol_flags::{DISCARDED, MERGE, SMALL_ADDRESS_LIMIT, TLS, WIDE_ADDRESS};
use bald_input_types::{FileId, FileRef, InputSectionId, InputSymbolId, SectionId, SymbolId, SymbolValue};
use bald_layout_assign_state::PreparedLayout;
use bald_layout_assign_symbols::prep::GlobalPrep;
use bald_layout_assign_symbols::section_sym_value;
use bald_layout_placement::{DROPPED, Deletions, EH_FRAME_SEC, MERGE_SEC, Placement, symbol_section};
use bald_parallel_write::{prefetch_ahead, prefetch_read};
use bald_resolve_types::Resolution;

pub struct FileSymbols<'link> {
    pub values: &'link [SymbolValue],
    pub symbol_flags: &'link [u8],
    pub local_symbols: &'link [(Sym, &'link [u8])],
    pub local_indices: &'link [u32],
}

const _: [(); std::mem::size_of::<(
    &'static [SymbolValue],
    &'static [u8],
    &'static [(Sym, &'static [u8])],
    &'static [u32],
)>()] = [(); std::mem::size_of::<FileSymbols<'static>>()];

pub struct FileSymbolContext<'a, 'link, 'retain> {
    pub storage: &'link LinkStorage,
    pub files: &'a [FileRef<'link>],
    pub resolution: &'a Resolution<'link>,
    pub layout: &'a PreparedLayout<'link>,
    pub prep: &'a GlobalPrep,
    pub discard_locals: bool,
    /// The assembler temporaries `.symtab` keeps (GNU ld's discard mode).
    pub temporaries: bald_args_common::Temporaries,
    pub gnu_unique: bool,
    pub deletions: &'a Deletions,
    pub retain: Option<&'a FxHashSet<&'retain [u8]>>,
    /// Sections ICF folded away, whose locals GNU-personality `.symtab` omits.
    pub folded: Option<&'a bald_folded_sections::FoldedSections>,
    /// A thunk-planning layout values eligible locals on demand instead
    /// (`bald_layout_local_value`); debug builds still assign and compare.
    pub lazy_locals: bool,
    /// GNU: the outputs left out of the image, filled on first use.
    pub removed: bald_par::Once<Vec<bool>>,
    pub stripped_debug: StrippedDebug<'a>,
}

/// LLD's `--strip-debug` leaves debug sections out of the layout without
/// discarding them, so their locals stay listed (see [`stripped_value`]).
/// Options mark it `Pending`; layout supplies the COMDAT discard masks,
/// whose sections LLD does discard.
#[derive(Clone, Copy, Debug, Default)]
pub enum StrippedDebug<'a> {
    #[default]
    Off,
    Pending,
    Masks(&'a [Option<Vec<bool>>]),
}
impl<'a> StrippedDebug<'a> {
    pub fn with_masks(self, masks: &'a [Option<Vec<bool>>]) -> Self {
        if matches!(self, Self::Off) { self } else { Self::Masks(masks) }
    }
}

impl<'a, 'link> FileSymbolContext<'a, 'link, '_> {
    /// GNU ld drops a local whose output section it removed as empty
    /// (crtbegin's `__TMC_LIST__` in `.tm_clone_table`); a global moves to a
    /// neighbour (`_bfd_nearby_section`). lld keeps both.
    fn in_removed_output(&self, placement: &Placement) -> bool {
        let Some(out) = placement.out_sec.output_section().filter(|_| !self.prep.lld) else {
            return false;
        };
        let removed = self.removed.get_or_init(|| {
            let mut removed = vec![true; self.layout.sections.outsecs.len()];
            for id in &self.layout.sections.order {
                removed[id.index()] = false;
            }
            removed
        });
        removed.get(out.index()).copied().unwrap_or(false)
    }
    fn local_layout(&self) -> bald_layout_local_value::LocalLayout<'a, 'link> {
        bald_layout_local_value::LocalLayout {
            placements: &self.layout.sections.placements,
            outsecs: &self.layout.sections.outsecs,
            merge: &self.layout.sections.merge,
            eh: &self.layout.synthetic.eh,
            eh_sec: self.layout.synthetic.eh_sec,
        }
    }
}

/// Whether `.symtab` leaves out an assembler temporary placed so: GNU ld's
/// default keeps those outside SHF_MERGE sections, except on RISC-V and
/// LoongArch, whose relaxation labels its backends never keep, and neither
/// do mold or Wild: Bald leaves those out in every mode. ld.lld keeps them,
/// which on a CMake LoongArch link was 520k of 532k locals, half the
/// output, and labels like `L0^A` that profilers then name code after.
/// LLD drops them in SHF_MERGE inputs even when `-O0` disables merging.
#[cold]
fn drops_temporary(
    temporaries: Temporaries,
    lld: bool,
    object: FileRef<'_>,
    placed: Option<(SectionId, &Placement)>,
) -> bool {
    match temporaries {
        Temporaries::None => true,
        Temporaries::All => false,
        Temporaries::OutsideMerge => {
            relaxing_machine(object.e_machine)
                || placed.is_some_and(|(section, placement)| {
                    placement.out_sec == MERGE_SEC
                        || lld && object.sections[section.index()].sh_flags & bald_elf_types::SHF_MERGE != 0
                })
        }
    }
}

/// Whether LLD's narrower temporary names (`.L` only) apply: not on the
/// relaxing machines, where every assembler temporary goes.
fn lld_labels(context: &FileSymbolContext<'_, '_, '_>, object: FileRef<'_>) -> bool {
    context.prep.lld && !relaxing_machine(object.e_machine)
}

/// The machines whose links delete instruction bytes and lay out again
/// until the deletions settle (RISC-V and LoongArch), and whose objects are
/// mostly assembler temporaries.
#[inline]
fn relaxing_machine(machine: u16) -> bool {
    machine == bald_elf_types::EM_RISCV || machine == bald_elf_types::EM_LOONGARCH
}

/// Locals per range when one file's are split across workers. Firefox's
/// Rust library alone held a worker for 10 ms after every other file.
const SPLIT_LOCALS: usize = 1 << 15;

pub fn build_file_symbols<'link>(
    par: &bald_par::Par,
    context: &FileSymbolContext<'_, 'link, '_>,
) -> Vec<FileSymbols<'link>> {
    let mut result = {
        if context.prep.arch == bald_elf_types::Arch::X86_64 && !context.layout.synthetic.got.no_relaxable_addresses {
            build_file_symbols_with_wide::<true>(par, context)
        } else {
            build_file_symbols_with_wide::<false>(par, context)
        }
    };
    if context.prep.merge_section_globals.load(std::sync::atomic::Ordering::Relaxed) {
        global_merge_sections(context, &mut result);
    }
    result
}

/// Global section symbols keep source identity even when their base fragment dies.
#[cold]
fn global_merge_sections<'link>(context: &FileSymbolContext<'_, 'link, '_>, result: &mut [FileSymbols<'link>]) {
    let globals: FxHashSet<_> = context
        .resolution
        .globals
        .iter()
        .enumerate()
        .filter_map(|(index, global)| {
            let bald_resolve_types::Definition::Section(reference) = global.def else {
                return None;
            };
            let object = context.files[reference.file.index()];
            let symbol = &object.symbols[reference.sym.index()];
            let section = object.sym_real_section(reference.sym.index())?;
            (symbol.sym_type() == STT_SECTION
                && context.layout.sections.placements[reference.file.index()][section.index()].out_sec == MERGE_SEC)
                .then_some(bald_input_types::GlobalId::from_usize_unchecked(index))
        })
        .collect();
    for (file, symbols) in result.iter_mut().enumerate() {
        let first = context.files[file].first_global;
        let mut flags = None;
        for (offset, global) in context.resolution.file_globals[file].iter().enumerate() {
            if globals.contains(global) {
                let bytes = flags.get_or_insert_with(|| symbols.symbol_flags.to_vec());
                bytes[first + offset] = (bytes[first + offset] & !DISCARDED) | MERGE;
            }
        }
        if let Some(flags) = flags {
            symbols.symbol_flags = context.storage.with_arena(|arena| {
                let bytes = arena.slice(flags.len(), 0u8);
                bytes.copy_from_slice(&flags);
                &*bytes
            });
        }
    }
}

fn build_file_symbols_with_wide<'link, const WIDE: bool>(
    par: &Par,
    context: &FileSymbolContext<'_, 'link, '_>,
) -> Vec<FileSymbols<'link>> {
    // RISC-V and LoongArch relaxation repeats assignment between serial
    // planning passes. Batch short file tasks so idle workers do not
    // repeatedly steal tiny jobs. Leave at least one batch per worker and
    // retain fine splitting for the other backends.
    let files_per_task = if context.files.first().is_some_and(|f| relaxing_machine(f.e_machine)) {
        (context.files.len() / rayon::current_num_threads()).clamp(1, 4)
    } else {
        1
    };
    par.iter(context.files)
        .with_min_len(files_per_task)
        .enumerate()
        .map_par(|par, (file_index, object)| {
            if relaxing_machine(object.e_machine) && !context.deletions.is_empty() {
                build_object_symbols::<true, WIDE>(par, context, file_index, object)
            } else {
                build_object_symbols::<false, WIDE>(par, context, file_index, object)
            }
        })
        .collect()
}

/// The cursor relaxing links keep over the current section's deletions.
type SectionCursor<'a> = Option<(bald_input_types::SectionId, Option<bald_layout_placement::SectionRemapper<'a>>)>;

/// The value LLD lists for a local of a section `--strip-debug` removed:
/// at SHN_ABS, its offset in the input section, or within its piece of a
/// mergeable one. None when LLD drops it: another section, a COMDAT loser,
/// or a `.L` label in a mergeable section under the default policy.
#[cold]
#[inline(never)]
fn stripped_value(
    context: &FileSymbolContext<'_, '_, '_>,
    (file_index, object): (usize, FileRef<'_>),
    section: bald_input_types::SectionId,
    symbol: &Sym,
) -> Option<u64> {
    let StrippedDebug::Masks(masks) = context.stripped_debug else { return None };
    let at = section.index();
    let shdr = object.sections.get(at)?;
    if shdr.sh_flags & (bald_elf_types::SHF_ALLOC | bald_elf_types::SHF_EXCLUDE) != 0 {
        return None;
    }
    let name = object.section_name(shdr);
    if !(name.starts_with(b".debug") || name.starts_with(b".zdebug_"))
        || masks.get(file_index).and_then(Option::as_deref).is_some_and(|mask| mask.get(at) == Some(&true))
    {
        return None;
    }
    if shdr.sh_flags & bald_elf_types::SHF_MERGE == 0 {
        return Some(symbol.st_value);
    }
    let label = assembler_local(object.sym_name(symbol), true);
    if label && context.temporaries == bald_args_common::Temporaries::OutsideMerge
        || shdr.sh_flags & bald_elf_types::SHF_COMPRESSED != 0
    {
        return None;
    }
    let (value, size) = (usize::try_from(symbol.st_value).ok()?, usize::try_from(shdr.sh_entsize).ok()?.max(1));
    if shdr.sh_flags & bald_elf_types::SHF_STRINGS == 0 {
        return Some((value % size) as u64);
    }
    // A piece starts after the last terminator before the value.
    let bytes = object.section_bytes(at).ok()?;
    let start = (0..value / size)
        .rev()
        .find(|&entry| bytes.get(entry * size..(entry + 1) * size).is_some_and(|e| e.iter().all(|&b| b == 0)))
        .map_or(0, |entry| (entry + 1) * size);
    Some((value - start) as u64)
}

/// Local symbol `index` of file `file_index`: write its value and merge
/// flag, and return its `.symtab` record when it has one. Inlined into both
/// walks: as a call it reloaded the layout's tables for every symbol.
#[inline(always)]
fn visit_local<'a, 'link, const CURSOR: bool, const IFUNCS: bool, const WIDE: bool>(
    context: &FileSymbolContext<'a, 'link, '_>,
    file_index: usize,
    (object, value_mask, direct_lld): (FileRef<'link>, u64, bool),
    index: usize,
    (value_slot, merge_slot): (&mut SymbolValue, &mut u8),
    ordinary_section: &mut SectionCursor<'a>,
    anchors: &FxHashSet<usize>,
) -> Option<(Sym, &'link [u8])> {
    let placements = &context.layout.sections.placements;
    let outsecs = &context.layout.sections.outsecs;
    let merge = &context.layout.sections.merge;
    let iplt = &context.layout.synthetic.iplt;
    let symbol = &object.symbols[index];
    let symbol_type = symbol.sym_type();
    let undefined = symbol.is_undef();
    let placed: Option<(bald_input_types::SectionId, &Placement)> =
        object.sym_real_section(index).and_then(|section_index| {
            placements[file_index].get(section_index.index()).map(|placement| (section_index, placement))
        });
    let omit_name = || {
        let tail = object.sym_name_tail(symbol);
        tail.first().copied().unwrap_or(0) == 0
            || assembler_local(tail, lld_labels(context, object))
                && !anchors.contains(&index)
                && drops_temporary(context.temporaries, context.prep.lld, object, placed)
    };
    let make_record = |(st_shndx, st_name), st_value, st_size| Sym {
        st_name,
        st_shndx,
        st_value,
        st_size,
        st_info: plain_binding(symbol.st_info, context.gnu_unique),
        st_other: symbol.st_other & context.prep.other_mask,
    };
    // LLD keeps ordinary locals even in folded sections. Use the same
    // placement for their address and section index in one pass.
    if direct_lld
        && symbol_type != STT_TLS
        && let Some((_, placement)) = placed
        && let Some(out) = placement.out_sec.output_section()
    {
        let value = outsecs[out.index()].addr.wrapping_add(placement.offset).wrapping_add(symbol.st_value) & value_mask;
        debug_assert_eq!(value, bald_layout_local_value::value(context.local_layout(), file_index, object, index));
        *value_slot = SymbolValue::resolved(value);
        *merge_slot = u8::from(WIDE && value >= SMALL_ADDRESS_LIMIT) * WIDE_ADDRESS;
        // Section symbols supply relocation values without named records.
        if symbol_type == STT_SECTION || omit_name() {
            return None;
        }
        let section = symbol_section(context.prep.sec_shndx[out.index()]);
        return Some((make_record(section, value, symbol.st_size), object.sym_name(symbol)));
    }
    if WIDE {
        // Store before reading even on discarded symbols to avoid zero-page faults.
        *value_slot = SymbolValue::ZERO;
    }
    let flags =
        (u8::from(symbol_type == STT_SECTION && placed.is_some_and(|(_, placement)| placement.out_sec == MERGE_SEC))
            * MERGE)
            | (u8::from(placed.is_some_and(|(_, placement)| placement.out_sec == DROPPED)) * DISCARDED)
            | (u8::from(symbol_type == STT_TLS && !undefined) * TLS);
    // A label in a rebuilt `.eh_frame` (crtend's `__FRAME_END__`) keeps its
    // place there, as GNU ld and lld list it; one in a dropped record goes.
    let eh_label =
        placed.filter(|(_, placement)| !undefined && placement.out_sec == EH_FRAME_SEC).and_then(|(section, _)| {
            let id = InputSectionId::new(FileId::from_usize_unchecked(file_index), section);
            context.layout.eh_frame_label(id, symbol.st_value)
        });
    let dropped = placed.is_some_and(|(_, placement)| {
        placement.out_sec == DROPPED || placement.out_sec == EH_FRAME_SEC && eh_label.is_none()
    });
    if let Some(address) = eh_label {
        *value_slot = SymbolValue::resolved(address);
    }
    // GNU records the resolver; a directly referenced lld IFUNC records its stub.
    let mut record_value = None;
    let mut canonical_ifunc = false;
    if !undefined && !dropped && eh_label.is_none() {
        let value = if !CURSOR
            && !context.deletions.moves_symbols()
            && !symbol.is_abs()
            && let Some((_, placement)) = placed
            && placement.out_sec.output_section().is_some()
        {
            outsecs[placement.out_sec.output_index()].addr.wrapping_add(placement.offset).wrapping_add(symbol.st_value)
        } else if CURSOR
            && !symbol.is_abs()
            && let Some((section, placement)) = placed
            && placement.out_sec.output_section().is_some()
        {
            let base = outsecs[placement.out_sec.output_index()].addr + placement.offset;
            if symbol.st_value == 0 {
                base
            } else if !context.deletions.moves_symbols() {
                base + symbol.st_value
            } else {
                if ordinary_section.as_ref().map(|(id, _)| *id) != Some(section) {
                    *ordinary_section = Some((
                        section,
                        context
                            .deletions
                            .section(InputSectionId::new(FileId::from_usize_unchecked(file_index), section))
                            .map(|deletions| deletions.remapper()),
                    ));
                }
                let (_, remapper) = ordinary_section.as_mut().unwrap();
                base + remapper.as_mut().map_or(symbol.st_value, |cursor| {
                    cursor.remap(bald_layout_placement::InputOffset(symbol.st_value)).0
                })
            }
        } else {
            section_sym_value(
                object,
                InputSymbolId::from_usize_unchecked(file_index, index),
                placed,
                outsecs,
                merge,
                context.deletions,
            )
            .unwrap_or(0)
        };
        let value = value & value_mask;
        *value_slot = SymbolValue::resolved(value);
        if IFUNCS
            && symbol_type == STT_GNU_IFUNC
            && let Some(&slot) = iplt
                .slots
                .get(&GotTarget::local(FileId::from_usize_unchecked(file_index), SymbolId::from_usize_unchecked(index)))
        {
            canonical_ifunc = context.prep.canonical_ifunc(
                symbol,
                iplt,
                GotTarget::local(FileId::from_usize_unchecked(file_index), SymbolId::from_usize_unchecked(index)),
            );
            record_value = (!canonical_ifunc).then_some(value);
            *value_slot = SymbolValue::resolved(context.prep.ifunc_address(
                slot,
                context.layout.synthetic.iplt_addr,
                context.layout.synthetic.igot_addr,
            ));
        }
    }
    debug_assert!(
        CURSOR
            || IFUNCS
            || context.deletions.moves_symbols()
            || !bald_layout_local_value::eligible(object)
            || value_slot.resolved_value()
                == bald_layout_local_value::value(context.local_layout(), file_index, object, index)
    );
    *merge_slot = flags | (u8::from(WIDE && value_slot.resolved_value() >= SMALL_ADDRESS_LIMIT) * WIDE_ADDRESS);
    // A dropped local stays only in a non-alloc section LLD's --strip-debug removed.
    let stripped_debug = |(section, placement): (bald_input_types::SectionId, &Placement)| {
        placement.out_sec == DROPPED
            && object.sections.get(section.index()).is_some_and(|shdr| shdr.sh_flags & bald_elf_types::SHF_ALLOC == 0)
    };
    if !context.prep.emit_symtab
        || context.discard_locals
        || symbol_type == STT_SECTION
        || undefined
        || dropped && (matches!(context.stripped_debug, StrippedDebug::Off) || !placed.is_some_and(stripped_debug))
    {
        return None;
    }
    let stripped = match placed {
        Some((section, _)) if dropped => Some(stripped_value(context, (file_index, object), section, symbol)?),
        _ => None,
    };
    if omit_name() || context.retain.is_some_and(|retain| !retain.contains(object.sym_name(symbol))) {
        return None;
    }
    // gold drops the locals of a folded section; LLD keeps them at the
    // kept copy's address, as both keep globals (Mold #1762).
    if !context.prep.lld
        && let (Some(folded), Some((section, _))) = (context.folded, placed)
        && folded.contains(&InputSectionId::new(FileId::from_usize_unchecked(file_index), section))
    {
        return None;
    }
    // Checked last: few locals reach it, and most of the rest are dropped labels.
    if placed.is_some_and(|(_, placement)| context.in_removed_output(placement)) {
        return None;
    }
    let (shndx, extended) = if canonical_ifunc {
        context.prep.ifunc_section(context.layout.synthetic.ifunc_sections).ok()?
    } else if symbol.is_abs() || stripped.is_some() {
        (SHN_ABS, 0)
    } else {
        let (_, placement) = placed?;
        symbol_section(if placement.out_sec == MERGE_SEC {
            let fragment = &merge[placement.merge_map().index()];
            context.prep.sec_shndx[fragment.outsec.index()]
        } else if placement.out_sec == EH_FRAME_SEC {
            context.prep.sec_shndx[context.layout.synthetic.eh_sec?.index()]
        } else {
            context.prep.sec_shndx[placement.out_sec.output_index()]
        })
    };
    let mut record = make_record(
        (shndx, extended),
        if let Some(value) = stripped {
            value
        } else if symbol_type == STT_TLS {
            (context.prep).local_tls_offset(symbol, value_slot.resolved_value(), file_index)
        } else {
            record_value.unwrap_or_else(|| value_slot.resolved_value())
        },
        placed.filter(|_| context.deletions.moves_symbols()).map_or(symbol.st_size, |(section, _)| {
            context.deletions.remap_size(
                InputSectionId::new(FileId::from_usize_unchecked(file_index), section),
                symbol.st_value,
                symbol.st_size,
            )
        }),
    );
    if IFUNCS
        && context.prep.lld
        && symbol_type == STT_GNU_IFUNC
        && iplt.canonical.contains(&GotTarget::local(
            FileId::from_usize_unchecked(file_index),
            SymbolId::from_usize_unchecked(index),
        ))
    {
        record.st_info = (record.st_info & 0xf0) | STT_FUNC;
        record.st_value = value_slot.resolved_value();
        if let Some(sections) = context.layout.synthetic.ifunc_sections {
            (record.st_shndx, record.st_name) = symbol_section(context.prep.sec_shndx[sections.iplt.index()]);
        }
    }
    Some((record, object.sym_name(symbol)))
}

/// Local symbol `index`'s scattered reads, fetched `LOCAL_AHEAD` symbols
/// before `visit_local` needs them: its section's placement and, when names
/// are emitted, the head of its name.
#[inline(always)]
fn prefetch_local(object: FileRef<'_>, placements: &[Placement], names: bool, index: usize) {
    if let Some(symbol) = object.symbols.get(index) {
        if let Some(placement) = placements.get(usize::from(symbol.st_shndx)) {
            prefetch_read(placement);
        }
        if names && let Some(name) = object.strtab.get(symbol.st_name as usize) {
            prefetch_read(name);
        }
    }
}

const LOCAL_AHEAD: usize = 16;

// Select the existing per-object IFUNC fact before the local-symbol walk.
#[inline]
fn build_object_symbols<'a, 'link, const CURSOR: bool, const WIDE: bool>(
    par: &Par,
    context: &FileSymbolContext<'a, 'link, '_>,
    file_index: usize,
    object: FileRef<'link>,
) -> FileSymbols<'link> {
    // Untyped references bound to TLS definitions need a check per global;
    // only links whose resolution saw mixed TLS bindings compile it in.
    match (object.symbol_features.has_ifunc(), context.resolution.mixed_tls) {
        (true, false) => build_object_symbols_inner::<CURSOR, true, WIDE, false>(par, context, file_index, object),
        (false, false) => build_object_symbols_inner::<CURSOR, false, WIDE, false>(par, context, file_index, object),
        (true, true) => build_object_symbols_inner::<CURSOR, true, WIDE, true>(par, context, file_index, object),
        (false, true) => build_object_symbols_inner::<CURSOR, false, WIDE, true>(par, context, file_index, object),
    }
}

#[inline]
fn build_object_symbols_inner<
    'a,
    'link,
    const CURSOR: bool,
    const IFUNCS: bool,
    const WIDE: bool,
    const MIXED_TLS: bool,
>(
    par: &Par,
    context: &FileSymbolContext<'a, 'link, '_>,
    file_index: usize,
    object: FileRef<'link>,
) -> FileSymbols<'link> {
    let placements = &context.layout.sections.placements;
    // ELF32 addresses wrap; ELF64 retains every bit. Select once per file,
    // including for locals split across workers, rather than per symbol.
    let value_mask = if object.elf32 { u32::MAX as u64 } else { u64::MAX };

    // Arena-backed: these tables live for the rest of the link, so a
    // malloc/free pair per file is pure overhead.
    let local_capacity = object.first_global.min(object.symbols.len());
    let names = context.prep.emit_symtab && !context.discard_locals;
    let direct_lld = names
        && context.prep.lld
        && !CURSOR
        && !IFUNCS
        && context.retain.is_none()
        && !context.deletions.moves_symbols();
    // Scan once per file, only for retained RISC-V relocation output.
    let mut anchors = FxHashSet::default();
    if context.prep.emit_relocs && object.e_machine == bald_elf_types::EM_RISCV {
        for section in 0..object.sections.len() {
            if let Ok(relas) = object.relas_for(section) {
                for rela in relas {
                    if matches!(
                        rela.rtype(),
                        bald_elf_types::R_RISCV_PCREL_LO12_I | bald_elf_types::R_RISCV_PCREL_LO12_S
                    ) {
                        anchors.insert(rela.sym() as usize);
                    }
                }
            }
        }
    }

    // Tiny objects often have only the undefined null local. Its zero value
    // and flags never produce a local output record.
    let no_locals = local_capacity == 1 && object.symbols[0].is_undef();
    // Common compiler objects add only an absolute FILE local. Use its
    // existing visitor so retain/discard modes and origin indices stay exact.
    let file_local = local_capacity == 2
        && object.symbols[0].is_undef()
        && object.symbols[1].sym_type() == STT_FILE
        && object.symbols[1].is_abs();
    if (no_locals || file_local)
        && object.symbols.len() - local_capacity == 1
        && !matches!(object.symbols[local_capacity].sym_type(), STT_TLS | STT_SECTION)
    {
        let id = context.resolution.file_globals[file_index][0];
        let global = &context.resolution.globals[id.index()];
        let value = context.resolution.values.get(id);
        // Nonzero ordinary globals take none of the merge/TLS/discard flags.
        if global.value(value).is_some_and(|value| value != 0) && !(MIXED_TLS && tls_definition(context, global)) {
            let mut file_value = SymbolValue::ZERO;
            let mut flag = 0;
            let record = file_local
                .then(|| {
                    visit_local::<CURSOR, IFUNCS, WIDE>(
                        context,
                        file_index,
                        (object, value_mask, direct_lld),
                        1,
                        (&mut file_value, &mut flag),
                        &mut None,
                        &anchors,
                    )
                })
                .flatten();
            let (values, records) = context.storage.with_arena(|arena| match record {
                Some(record) => {
                    // This is the NULL + FILE + global shape. Pack the value
                    // table and its FILE record into one retained allocation.
                    let packed = arena.slice(1, ([SymbolValue::ZERO, file_value, value], record));
                    (&packed[0].0[..], std::slice::from_ref(&packed[0].1))
                }
                None => {
                    let values = arena.slice(object.symbols.len(), SymbolValue::ZERO);
                    if file_local {
                        values[1] = file_value;
                    }
                    values[local_capacity] = value;
                    (&*values, &[] as &[(Sym, &'link [u8])])
                }
            });
            return FileSymbols {
                values,
                symbol_flags: match (file_local, WIDE && value.resolved_value() >= SMALL_ADDRESS_LIMIT) {
                    (true, true) => &[0, 0, WIDE_ADDRESS],
                    (true, false) => &[0, 0, 0],
                    (false, true) => &[0, WIDE_ADDRESS],
                    (false, false) => &[0, 0],
                },
                local_symbols: records,
                local_indices: if context.prep.record_origins && record.is_some() { &[1] } else { &[] },
            };
        }
    }
    let split = !CURSOR && local_capacity >= 2 * SPLIT_LOCALS && rayon::current_num_threads() > 1;
    let empty: (Sym, &[u8]) = (Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 }, &[]);
    let (values, symbol_flags) = context.storage.with_arena(|arena| {
        (arena.slice_zeroed::<SymbolValue>(object.symbols.len()), arena.slice_zeroed::<u8>(object.symbols.len()))
    });
    let mut local_symbols: &mut [(Sym, &'link [u8])] = &mut [];
    let mut local_indices: &mut [u32] = &mut [];
    let file_placements: &[Placement] = &placements[file_index][..];
    let ahead_on = prefetch_ahead();
    let prefetch = |index: usize| {
        if ahead_on && index < local_capacity {
            prefetch_local(object, file_placements, names, index);
        }
    };
    let lazy = context.lazy_locals
        && !CURSOR
        && !IFUNCS
        && !cfg!(debug_assertions)
        && !context.deletions.moves_symbols()
        && bald_layout_local_value::eligible(object)
        // MTE descriptor finalization reads winning tagged definitions' values
        // even in the otherwise disposable thunk-planning layout.
        && context
            .layout
            .dyn_info
            .as_ref()
            .and_then(|dynamic| dynamic.layout.memtag_globals.as_ref())
            .is_none_or(|state| !state.tags.has_file(file_index));
    // Reserve a GNU FILE slot before the locals so inserting it never
    // requires copying the whole table. Its origin stays zero.
    let prefix = usize::from(
        !lazy
            && names
            && !context.prep.lld
            && local_capacity != 0
            && !object.symbols[..local_capacity].iter().any(|symbol| symbol.sym_type() == STT_FILE),
    );
    // RISC-V and LoongArch assemblers retain many temporary labels (`.L`,
    // `L0^A`) that need values but never output symbol records, so start
    // the record capacity small.
    let local_record_capacity =
        prefix + if relaxing_machine(object.e_machine) && names { local_capacity.min(64) } else { local_capacity };
    // Lazy planning leaves the arena's zero flags in place.
    if !lazy && split {
        // Ranges of locals in parallel, each collecting its own records;
        // the records then concatenate in symbol order.
        let parts: Vec<Vec<(Sym, &'link [u8], u32)>> = par
            .chunks_mut(&mut values[..local_capacity], SPLIT_LOCALS)
            .zip(par.chunks_mut(&mut symbol_flags[..local_capacity], SPLIT_LOCALS))
            .enumerate()
            .map(|(part, (values, symbol_flags))| {
                let first = part * SPLIT_LOCALS;
                // A dense chunk can otherwise copy its records at every growth.
                let capacity = if names && !relaxing_machine(object.e_machine) { values.len() } else { 0 };
                let mut records = Vec::with_capacity(capacity);
                let mut cursor = None;
                (first..first + LOCAL_AHEAD).for_each(prefetch);
                for (offset, (value, merge_flag)) in values.iter_mut().zip(symbol_flags).enumerate() {
                    let index = first + offset;
                    prefetch(index + LOCAL_AHEAD);
                    if let Some((sym, name)) = visit_local::<CURSOR, IFUNCS, WIDE>(
                        context,
                        file_index,
                        (object, value_mask, direct_lld),
                        index,
                        (value, merge_flag),
                        &mut cursor,
                        &anchors,
                    ) {
                        records.push((sym, name, index as u32));
                    }
                }
                records
            })
            .collect();
        let count = prefix + parts.iter().map(Vec::len).sum::<usize>();
        context.storage.with_arena(|arena| {
            if names {
                let rows = parts.iter().flatten().map(|&(sym, name, _)| (sym, name));
                local_symbols = arena.slice_from_iter(count, std::iter::repeat_n(empty, prefix).chain(rows));
            }
            if context.prep.record_origins {
                let origins = parts.iter().flatten().map(|&(_, _, index)| index);
                local_indices = arena.slice_from_iter(count, std::iter::repeat_n(0, prefix).chain(origins));
            }
        });
    } else if !lazy {
        let mut ordinary_section = None;
        // The ELF symbol table is already partitioned at first_global.
        // Keep locals and globals in separate hot loops.
        (0..LOCAL_AHEAD).for_each(prefetch);
        let mut visit = |index: usize, direct| {
            prefetch(index + LOCAL_AHEAD);
            visit_local::<CURSOR, IFUNCS, WIDE>(
                context,
                file_index,
                (object, value_mask, direct),
                index,
                (&mut values[index], &mut symbol_flags[index]),
                &mut ordinary_section,
                &anchors,
            )
        };
        if !names {
            // Still evaluate values and flags when the caller discards locals.
            for index in 0..local_capacity {
                visit(index, false);
            }
        } else if direct_lld && !context.prep.record_origins && local_capacity == local_record_capacity {
            // No GNU FILE prefix or origin table. Keep input indices out of
            // the iterator and specialize the ordinary LLD case once per file.
            let records = (0..local_capacity).filter_map(|index| visit(index, true));
            local_symbols = context.storage.with_arena(|arena| arena.slice_from_iter(local_capacity, records));
        } else {
            let mut records =
                (0..local_capacity).filter_map(|index| visit(index, direct_lld).map(|record| (index, record)));
            context.storage.with_arena(|arena| {
                if context.prep.record_origins {
                    local_indices = arena.slice_zeroed::<u32>(local_record_capacity);
                }
                let rows = records.by_ref().enumerate().map(|(i, (index, record))| {
                    if context.prep.record_origins {
                        local_indices[prefix + i] = index as u32;
                    }
                    record
                });
                local_symbols =
                    arena.slice_from_iter(local_record_capacity, std::iter::repeat_n(empty, prefix).chain(rows));
            });
            // If the initial buffer filled, finish visiting the remaining
            // symbols, even if none of them emit records.
            if let Some((index, record)) = records.next() {
                let local_count = local_symbols.len();
                // Bound remaining records without excluding RISC-V relocation anchors.
                let anchors_possible = context.prep.emit_relocs && object.e_machine == bald_elf_types::EM_RISCV;
                let drop_temps =
                    !anchors_possible && drops_temporary(context.temporaries, context.prep.lld, object, None);
                let remaining = object.symbols[index..local_capacity]
                    .iter()
                    .filter(|symbol| {
                        let name = object.sym_name_tail(symbol);
                        name.first().copied().unwrap_or(0) != 0
                            && !(drop_temps && assembler_local(name, lld_labels(context, object)))
                    })
                    .count();
                let capacity = local_count + remaining;
                context.storage.with_arena(|arena| {
                    if context.prep.record_origins {
                        let grown = arena.slice_zeroed::<u32>(capacity);
                        grown[..local_count].copy_from_slice(local_indices);
                        local_indices = grown;
                    }
                    let rest = std::iter::once((index, record)).chain(records.by_ref()).enumerate().map(
                        |(i, (index, record))| {
                            if context.prep.record_origins {
                                local_indices[local_count + i] = index as u32;
                            }
                            record
                        },
                    );
                    local_symbols = arena.slice_from_iter(capacity, local_symbols.iter().copied().chain(rest));
                });
                assert!(records.next().is_none());
            }
        }
    }
    // Each global's resolved value is a scattered read of the resolution
    // table; fetch a few ahead so the misses overlap.
    const AHEAD: usize = 16;
    let file_globals = &context.resolution.file_globals[file_index];
    let dead = &context.resolution.gc_dead_globals;
    let prefetch_global = |offset: usize| {
        if ahead_on
            && let Some(&id) = file_globals.get(offset)
            && !dead.get(id.index() / 64).is_some_and(|word| word & (1 << (id.index() % 64)) != 0)
            && let Some(global) = context.resolution.globals.get(id.index())
        {
            prefetch_read(&global.def);
            if let Some(value) = context.resolution.values.as_slice().get(id.index()) {
                prefetch_read(value);
            }
        }
    };
    for offset in 0..AHEAD {
        prefetch_global(offset);
    }
    for (global_offset, symbol) in object.symbols[local_capacity..].iter().enumerate().filter(|_| !lazy) {
        prefetch_global(global_offset + AHEAD);
        let index = local_capacity + global_offset;
        let symbol_type = symbol.sym_type();
        let placed = if symbol_type == STT_SECTION {
            object.sym_real_section(index).and_then(|section_index| {
                placements[file_index].get(section_index.index()).map(|placement| (section_index, placement))
            })
        } else {
            None
        };
        let global_index = file_globals[global_offset];
        let merge = symbol_type == STT_SECTION && placed.is_some_and(|(_, placement)| placement.out_sec == MERGE_SEC);
        let (value, flags) =
            global_slot::<WIDE, MIXED_TLS>(context, (file_index, object), index, global_index, (symbol_type, merge));
        values[index] = value;
        symbol_flags[index] = flags;
    }
    if local_symbols.len() == prefix {
        local_symbols = &mut [];
    } else if prefix != 0 {
        let (path, member) = object.source().encoded_parts();
        let name = member.unwrap_or(path).rsplit(['/', '\\']).next().unwrap_or(path).as_bytes();
        local_symbols[0] = (Sym { st_info: STT_FILE, st_shndx: SHN_ABS, ..empty.0 }, name);
    }
    let indices = if context.prep.record_origins { &local_indices[..local_symbols.len()] } else { &[] };
    FileSymbols { values, symbol_flags, local_symbols, local_indices: indices }
}

/// The value and flag byte a file's global symbol `index` reads when it
/// resolves to `global_index` (`build_object_symbols` fills the globals
/// with these); `merge` is a section symbol placed in a merged section.
#[inline(always)]
pub fn global_slot<const WIDE: bool, const MIXED_TLS: bool>(
    context: &FileSymbolContext<'_, '_, '_>,
    (file_index, object): (usize, FileRef<'_>),
    index: usize,
    global_index: bald_input_types::GlobalId,
    (symbol_type, merge): (u8, bool),
) -> (SymbolValue, u8) {
    let dead = &context.resolution.gc_dead_globals;
    let swept = dead.get(global_index.index() / 64).is_some_and(|word| word & (1 << (global_index.index() % 64)) != 0);
    let (value, discarded, import_flags, tls) = if swept {
        (bald_input_types::SymbolValue::ZERO, true, 0, false)
    } else {
        let global = &context.resolution.globals[global_index.index()];
        // A TLS reference bound to an untyped script symbol (`tbeg = .` in
        // `.tdata`) reads its address, as in lld, not its offset.
        let tls = symbol_type == STT_TLS
            && (!matches!(global.def, bald_resolve_types::Definition::LinkerDefined)
                || global.name() == b"_TLS_MODULE_BASE_"
                || context.resolution.script_symbol(global_index).is_some_and(|script| script.sym_type == STT_TLS))
            || MIXED_TLS && symbol_type == STT_NOTYPE && tls_definition(context, global);
        let value = context.resolution.values.get(global_index);
        // A surviving definition at address zero is not a discarded target.
        let discarded =
            global.value(value) == Some(0) && discarded_global(context, object, file_index, index, global.def);
        use bald_input_types::symbol_flags::{DEFERRED, UNBOUND_IMPORT};
        // Value assignment leaves every unbound/deferred import at zero.
        let import_flags = if value.resolved_value() != 0 {
            0
        } else {
            match global.def {
                bald_resolve_types::Definition::WeakUndef => UNBOUND_IMPORT,
                bald_resolve_types::Definition::DeferredUndef => UNBOUND_IMPORT | DEFERRED,
                bald_resolve_types::Definition::Dynamic { .. } => {
                    u8::from(context.layout.dyn_info.as_ref().is_none_or(|dynamic| {
                        dynamic.metadata.shared
                            || (value.resolved_value() == 0
                                && !dynamic.metadata.canonical_plts.contains(&global_index)
                                && !dynamic.metadata.copies.iter().any(|copy| copy.global == global_index))
                    })) * UNBOUND_IMPORT
                }
                bald_resolve_types::Definition::Section(_)
                | bald_resolve_types::Definition::Common { .. }
                | bald_resolve_types::Definition::LinkerDefined
                | bald_resolve_types::Definition::Absolute { .. }
                | bald_resolve_types::Definition::DiscardedCommon { .. } => 0,
            }
        };
        (value, discarded, import_flags, tls)
    };
    (
        value,
        (u8::from(merge) * MERGE)
            | (u8::from(WIDE && value.resolved_value() >= SMALL_ADDRESS_LIMIT) * WIDE_ADDRESS)
            | import_flags
            | (u8::from(discarded) * DISCARDED)
            | (u8::from(tls) * TLS),
    )
}

/// Whether `global` is bound to an STT_TLS definition. LLD links an untyped
/// reference (`extern int errno;`) to one and resolves it as a typed one,
/// to the variable's offset in the TLS segment; GNU ld refuses the link.
/// Only the `MIXED_TLS` instantiations call it: ordinary links have no
/// global with mixed TLS bindings
/// ([`bald_resolve_types::Resolution::mixed_tls`]).
#[inline]
fn tls_definition(context: &FileSymbolContext<'_, '_, '_>, global: &bald_resolve_types::Global<'_>) -> bool {
    use bald_resolve_types::{Definition, TLS_COMMON, TLS_REFERENCE};
    global.tls & (TLS_REFERENCE | TLS_COMMON) != 0
        && match global.def {
            Definition::Section(target) => {
                context.files[target.file.index()].symbols[target.sym.index()].sym_type() == STT_TLS
            }
            Definition::Common { .. } => global.tls & TLS_COMMON != 0,
            Definition::Dynamic { .. }
            | Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::DiscardedCommon { .. } => false,
        }
}

/// The zero-valued global's winning definition determines whether it was
/// discarded. A lost weak copy may resolve to a live absolute zero elsewhere.
#[cold]
fn discarded_global(
    context: &FileSymbolContext<'_, '_, '_>,
    object: FileRef<'_>,
    file_index: usize,
    symbol: usize,
    definition: bald_resolve_types::Definition,
) -> bool {
    use bald_resolve_types::Definition;
    let (object, file, symbol) = match definition {
        Definition::DiscardedCommon { .. } => return true,
        Definition::Section(target) => (context.files[target.file.index()], target.file.index(), target.sym.index()),
        Definition::WeakUndef | Definition::DeferredUndef => (object, file_index, symbol),
        Definition::Dynamic { source, .. } if source == bald_resolve_types::DynamicSource::UNRESOLVED => {
            // LLD shared output permits this ordinary dynamic import; GNU's
            // deliberate discarded-reference policy diagnoses it instead.
            if context.prep.lld {
                return false;
            }
            (object, file_index, symbol)
        }
        Definition::Common { .. }
        | Definition::LinkerDefined
        | Definition::Absolute { .. }
        | Definition::Dynamic { .. } => return false,
    };
    object
        .sym_real_section(symbol)
        .and_then(|section| context.layout.sections.placements[file].get(section.index()))
        .is_some_and(|placement| placement.out_sec == DROPPED)
}
