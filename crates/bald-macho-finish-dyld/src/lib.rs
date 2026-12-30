use bald_macho_name_map::{NameMap, NameSet};

use anyhow::Result;
use bald_macho_core::{Def, Imports, MachoPlacements, OutSec, OutputMode, SegOut};
use bald_macho_dyld as macho_dyld;
use bald_macho_ids::{AtomId, DylibOrdinal, OutputSegmentId, TlvpSlotId};
use bald_macho_input::MachoObject;
use bald_macho_layout::ImageLayout;
use bald_macho_link_util::{DataPointers, NamedBind, PointerInputs, collect_pointers};
use bald_macho_names::{NameId, NameTable, ObjectNames};
use bald_macho_opcodes::{Bind, Rebase, WeakBind};
use bald_macho_types::{BIND_SPECIAL_DYLIB_FLAT_LOOKUP, BIND_SPECIAL_DYLIB_WEAK_LOOKUP, S_ATTR_PURE_INSTRUCTIONS};
use rustc_hash::{FxHashMap, FxHashSet};

pub struct DyldContext<'a> {
    pub objects: &'a [MachoObject<'a>],
    pub placements: &'a MachoPlacements,
    pub names: &'a NameTable<'a>,
    pub object_names: &'a ObjectNames,
    pub globals: &'a NameMap<Def>,
    pub import_ordinals: &'a NameMap<DylibOrdinal>,
    pub weak_imports: &'a NameSet,
    pub imported_weak_defs: &'a NameSet,
    /// Exported weak definitions of this image that dyld may coalesce with
    /// another image's copy: classic references need rebases and weak binds.
    pub weak_defs: &'a NameSet,
    /// Strong exports replacing dependency weak definitions, for classic dyld.
    pub strong_overrides: &'a [&'a [u8]],
    /// Those of `weak_defs` bound by flat lookup instead (-flat_namespace).
    pub interposable: &'a NameSet,
}

pub struct DyldImage<'a> {
    pub sections: &'a [OutSec],
    pub layout: &'a ImageLayout,
    pub base: u64,
    pub page: u64,
}

pub struct DyldFixups<'a> {
    pub imports: &'a Imports,
    pub local_got_rebases: &'a [u64],
    pub tlvp_rebases: &'a [(u64, u64)],
    pub tlvp_imports: &'a [(TlvpSlotId, NameId)],
    pub got_names: &'a [NameId],
    pub got_addr: u64,
    pub tlvp_addr: u64,
    /// The compact-unwind personalities, whose GOT slots arm64e signs.
    pub personalities: &'a FxHashMap<bald_macho_names::SymbolKey, bald_macho_ids::PersonalityId>,
}

pub struct DyldMode {
    pub output: OutputMode,
    pub platform_version: (u32, u32, u32),
    pub arch: bald_macho_core::Arch,
    /// `-no_pie`: the image loads where it was linked, so nothing is
    /// rebased; binds still apply.
    pub no_pie: bool,
}

pub struct DyldInput<'a> {
    pub context: DyldContext<'a>,
    pub image: DyldImage<'a>,
    pub fixups: DyldFixups<'a>,
    pub mode: DyldMode,
}

/// Chained fixups carry weak lookup imports in place of classic weak-bind
/// opcodes. A plan holds the pending chains until the image is relocated.
pub enum FixupBlobs<C> {
    Classic { rebase: Vec<u8>, bind: Vec<u8>, weak_bind: Vec<u8> },
    Chained(C),
}

pub struct DyldBlobs<C = Vec<u8>> {
    pub fixups: FixupBlobs<C>,
    /// MH_BINDS_TO_WEAK: some location is weak-bound, in either format.
    pub binds_to_weak: bool,
    pub function_starts: Vec<u8>,
    pub import_symbols: Vec<NameId>,
    pub import_ordinals: NameMap<DylibOrdinal>,
}

pub struct DyldPlan<'a>(DyldBlobs<Result<ChainedInput<'a>>>);

impl DyldPlan<'_> {
    /// Whether `apply` changes a pointer in the segment that holds the code.
    pub fn changes_text(&self) -> bool {
        let FixupBlobs::Chained(Ok(input)) = &self.0.fixups else { return false };
        input.planned.order.first().is_some_and(|&(offset, _)| offset < input.layout.text_vmsize)
    }

    /// Thread the chained fixups through the relocated image, whose bytes
    /// from the file offset `start` on are `output`. Unless `start`
    /// is 0, `changes_text` must be false.
    pub fn apply(self, par: &bald_par::Par, output: &mut [u8], start: usize) -> Result<DyldBlobs> {
        let DyldBlobs { fixups, binds_to_weak, function_starts, import_symbols, import_ordinals } = self.0;
        let fixups = match fixups {
            FixupBlobs::Classic { rebase, bind, weak_bind } => FixupBlobs::Classic { rebase, bind, weak_bind },
            FixupBlobs::Chained(input) => FixupBlobs::Chained(build_chained(par, output, start, input?)?),
        };
        Ok(DyldBlobs { fixups, binds_to_weak, function_starts, import_symbols, import_ordinals })
    }
}

pub fn plan<'a>(par: &bald_par::Par, input: DyldInput<'a>) -> Result<DyldPlan<'a>> {
    let DyldInput {
        context:
            DyldContext {
                objects,
                placements,
                names,
                object_names,
                globals,
                import_ordinals,
                weak_imports,
                imported_weak_defs,
                weak_defs,
                strong_overrides,
                interposable,
            },
        image: DyldImage { sections, layout, base, page },
        fixups:
            DyldFixups {
                imports,
                local_got_rebases,
                tlvp_rebases,
                tlvp_imports,
                got_names,
                got_addr,
                tlvp_addr,
                personalities,
            },
        mode: DyldMode { output: output_mode, arch, platform_version, no_pie },
    } = input;
    let chained = layout.chained.is_some();
    let data_segments = &layout.data_segs;
    // libunwind authenticates a personality's slot on arm64e.
    let signed_slots = if layout.arm64e {
        personality_slots(personalities, imports, objects, object_names)
    } else {
        FxHashSet::default()
    };
    let dylib = output_mode.is_dylib_like();

    let text_segment = OutputSegmentId::from_usize_unchecked(if dylib || base == 0 { 0 } else { 1 });
    let import_set: NameMap<DylibOrdinal> = imports
        .names
        .iter()
        .map(|name| {
            (
                name,
                import_ordinals
                    .get(&name)
                    .copied()
                    .unwrap_or(DylibOrdinal::from_raw(i64::from(BIND_SPECIAL_DYLIB_FLAT_LOOKUP))),
            )
        })
        .collect();

    let function_starts = build_function_starts(par, objects, placements, sections, base);
    let mut rebase_blob = Vec::new();
    let mut bind_blob = Vec::new();
    let mut weak_bind_blob = Vec::new();
    let mut binds_to_weak = false;
    let mut all_rebases: Vec<Rebase> = Vec::new();
    let mut all_binds: Vec<Bind> = Vec::new();
    let mut used = UsedImports::default();

    if output_mode.has_dyld() {
        let mut pointers = collect_pointers(
            par,
            &PointerInputs {
                names,
                weak_imports,
                out_sections: sections,
                placements,
                objects,
                globals,
                object_names,
                imports: &import_set,
                text_segment_index: text_segment,
                data_segments,
                image_base: base,
                text_vmsize: layout.text_vmsize,
                weak_defs,
                no_pie,
            },
        )?;
        let slots = Slots {
            segments: SlotSegments { data: data_segments, text: text_segment, base },
            signed: &signed_slots,
            names,
            weak_imports,
            imports: &import_set,
        };
        slots.local(imports, weak_defs, local_got_rebases, tlvp_rebases, no_pie, &mut pointers)?;
        let mut binds = Vec::new();
        slots.globals(got_names, got_addr, arch.ptr_size(), &mut used, &mut binds)?;
        slots.threads(tlvp_imports, tlvp_addr, &mut used, &mut binds)?;
        let DataPointers { mut rebases, mut weak_binds, direct_binds } = pointers;
        used.bind(direct_binds, &mut binds);
        // A flat-namespace dylib's own strong exports are bound by name,
        // not coalesced.
        if !interposable.is_empty() {
            weak_binds = Coalesced { names, imports: interposable }.flat(weak_binds, &mut binds);
        }
        let coalesced = Coalesced { names, imports: imported_weak_defs };
        binds_to_weak = !weak_binds.is_empty()
            || (!imported_weak_defs.is_empty() && binds.iter().any(|row| coalesced.has(&row.name)));
        if chained {
            coalesced.chain(&mut binds, weak_binds);
            all_rebases = rebases;
            all_binds = binds;
        } else {
            coalesced.repeat(&binds, no_pie, &mut rebases, &mut weak_binds);
            use macho_dyld::PointerWidth;
            let width = if arch.is_64() { PointerWidth::Bits64 } else { PointerWidth::Bits32 };
            rebase_blob = macho_dyld::encode_rebase_for_width(rebases, width)?;
            bind_blob = macho_dyld::encode_bind(&binds)?;
            weak_bind_blob = macho_dyld::encode_weak_bind(weak_binds, strong_overrides)?;
        }
    }

    let fixups = if chained {
        FixupBlobs::Chained(plan_chained(par, all_binds, all_rebases, layout, text_segment, base).map(|planned| {
            ChainedInput {
                planned,
                layout,
                text_segment,
                base,
                page,
                legacy_chained: !offset_chained_pointers(platform_version),
            }
        }))
    } else {
        FixupBlobs::Classic { rebase: rebase_blob, bind: bind_blob, weak_bind: weak_bind_blob }
    };
    Ok(DyldPlan(DyldBlobs {
        fixups,
        binds_to_weak,
        function_starts,
        import_symbols: used.symbols,
        import_ordinals: import_set,
    }))
}

/// Names that dyld finds otherwise than their binds say: the weak definitions
/// that this image takes from others, or its own that are interposable.
struct Coalesced<'a> {
    names: &'a NameTable<'a>,
    imports: &'a NameSet,
}

impl Coalesced<'_> {
    #[inline]
    fn has(&self, name: &[u8]) -> bool {
        match self.names.find(name) {
            Some(name) => self.imports.contains(&name),
            None => false,
        }
    }

    /// Takes the binds of these names from `weak_binds`.
    fn flat(&self, weak_binds: Vec<WeakBind>, binds: &mut Vec<Bind>) -> Vec<WeakBind> {
        let mut weak = Vec::new();
        for row in weak_binds {
            if self.has(&row.name) {
                binds.push(Bind {
                    seg: row.seg,
                    seg_off: row.seg_off,
                    dylib_ordinal: DylibOrdinal::from_raw(i64::from(BIND_SPECIAL_DYLIB_FLAT_LOOKUP)),
                    name: row.name,
                    addend: row.addend,
                    weak: false,
                    auth: row.auth,
                });
            } else {
                weak.push(row);
            }
        }
        weak
    }

    /// Chained fixups: an import with the weak-lookup ordinal is the analogue
    /// of a weak-bind opcode.
    fn chain(&self, binds: &mut Vec<Bind>, weak_binds: Vec<WeakBind>) {
        let weak_lookup = DylibOrdinal::from_raw(i64::from(BIND_SPECIAL_DYLIB_WEAK_LOOKUP));
        if !self.imports.is_empty() {
            for row in binds.iter_mut() {
                if self.has(&row.name) {
                    row.dylib_ordinal = weak_lookup;
                }
            }
        }
        binds.reserve(weak_binds.len());
        for row in weak_binds {
            binds.push(Bind {
                seg: row.seg,
                seg_off: row.seg_off,
                dylib_ordinal: weak_lookup,
                name: row.name,
                addend: row.addend,
                weak: false,
                auth: row.auth,
            });
        }
    }

    /// Classic opcodes: a location that is weak-bound has a default first.
    /// Coalescing can keep this image's definition without rewriting its weak
    /// locations, so their linked defaults slide. For another image's, dyld
    /// keeps the provider's bind and coalesces the location as well.
    fn repeat(&self, binds: &[Bind], no_pie: bool, rebases: &mut Vec<Rebase>, weak_binds: &mut Vec<WeakBind>) {
        if !no_pie {
            rebases.reserve(weak_binds.len());
            for row in weak_binds.iter() {
                rebases.push(Rebase { seg: row.seg, seg_off: row.seg_off, auth: row.auth });
            }
        }
        if self.imports.is_empty() {
            return;
        }
        for row in binds {
            if self.has(&row.name) {
                weak_binds.push(WeakBind {
                    seg: row.seg,
                    seg_off: row.seg_off,
                    name: row.name.clone(),
                    addend: row.addend,
                    auth: row.auth,
                });
            }
        }
    }
}

/// The segments that slots are in.
struct SlotSegments<'a> {
    data: &'a [SegOut],
    text: OutputSegmentId,
    base: u64,
}

impl SlotSegments<'_> {
    /// The segment of a slot, and where it is in there. dyld makes only
    /// SG_READ_ONLY segments writable while it applies fixups; `-segprot` may
    /// map another read-only.
    fn find(&self, address: u64) -> Result<(OutputSegmentId, u64)> {
        for (index, segment) in self.data.iter().enumerate() {
            if address >= segment.vmaddr && address < segment.vmaddr + segment.vmsize {
                if segment.initprot & bald_macho_types::VM_PROT_WRITE == 0
                    && segment.flags & bald_macho_types::SG_READ_ONLY == 0
                {
                    return Err(unwritable(segment, address));
                }
                return Ok((
                    OutputSegmentId::from_usize_unchecked(self.text.index() + 1 + index),
                    address - segment.vmaddr,
                ));
            }
        }
        Ok((self.text, address - self.base))
    }
}

#[cold]
fn unwritable(segment: &SegOut, address: u64) -> anyhow::Error {
    anyhow::anyhow!("linker-made pointer at {address:#x} needs a fixup, but segment {} is not writable", segment.name)
}

/// The pointers that the linker makes, in `__got` and `__thread_ptrs`.
struct Slots<'a> {
    segments: SlotSegments<'a>,
    /// Those that libunwind authenticates.
    signed: &'a FxHashSet<u64>,
    names: &'a NameTable<'a>,
    weak_imports: &'a NameSet,
    imports: &'a NameMap<DylibOrdinal>,
}

impl Slots<'_> {
    fn auth(&self, address: u64) -> Option<bald_macho_chain_encoding::Auth> {
        if self.signed.contains(&address) { Some(bald_macho_chain_encoding::Auth::FUNCTION_SLOT) } else { None }
    }

    /// The bind of a slot for another image's definition.
    fn bind(&self, name: NameId, address: u64) -> Result<Bind> {
        let (seg, seg_off) = self.segments.find(address)?;
        Ok(Bind {
            seg,
            seg_off,
            auth: self.auth(address),
            dylib_ordinal: self.imports.get(&name).copied().unwrap_or(DylibOrdinal::SELF),
            name: self.names[name].to_vec(),
            addend: 0,
            weak: self.weak_imports.contains(&name),
        })
    }

    /// The slots of `__got` for definitions of other images.
    fn globals(
        &self,
        names: &[NameId],
        start: u64,
        size: u64,
        used: &mut UsedImports,
        binds: &mut Vec<Bind>,
    ) -> Result<()> {
        let mut address = start;
        for &name in names {
            used.push(name);
            binds.push(self.bind(name, address)?);
            address += size;
        }
        Ok(())
    }

    /// Those of `__thread_ptrs`.
    fn threads(
        &self,
        slots: &[(TlvpSlotId, NameId)],
        start: u64,
        used: &mut UsedImports,
        binds: &mut Vec<Bind>,
    ) -> Result<()> {
        for &(index, name) in slots {
            used.push(name);
            binds.push(self.bind(name, start + (index.index() * 8) as u64)?);
        }
        Ok(())
    }

    /// The slots for definitions of this image that dyld may coalesce are
    /// weak-bound: it points them at whichever image's copy wins.
    fn share(
        &self,
        slots: &[(NameId, u64)],
        weak_defs: &NameSet,
        shared: &mut FxHashSet<u64>,
        weak_binds: &mut Vec<WeakBind>,
    ) -> Result<()> {
        for &(name, address) in slots {
            if weak_defs.contains(&name) {
                shared.insert(address);
                let (seg, seg_off) = self.segments.find(address)?;
                let auth = self.auth(address);
                weak_binds.push(WeakBind { seg, seg_off, name: self.names[name].to_vec(), addend: 0, auth });
            }
        }
        Ok(())
    }

    /// The rebases of slots, unless they are weak-bound.
    fn slide(&self, slots: &[u64], shared: &FxHashSet<u64>, rebases: &mut Vec<Rebase>) -> Result<()> {
        for &address in slots {
            self.rebase(address, shared, rebases)?;
        }
        Ok(())
    }

    fn slide_threads(&self, slots: &[(u64, u64)], shared: &FxHashSet<u64>, rebases: &mut Vec<Rebase>) -> Result<()> {
        for &(_, address) in slots {
            self.rebase(address, shared, rebases)?;
        }
        Ok(())
    }

    #[inline]
    fn rebase(&self, address: u64, shared: &FxHashSet<u64>, rebases: &mut Vec<Rebase>) -> Result<()> {
        if !shared.contains(&address) {
            let (seg, seg_off) = self.segments.find(address)?;
            rebases.push(Rebase { seg, seg_off, auth: self.auth(address) });
        }
        Ok(())
    }

    /// Slots for definitions of this image.
    fn local(
        &self,
        imports: &Imports,
        weak_defs: &NameSet,
        local_got: &[u64],
        threads: &[(u64, u64)],
        no_pie: bool,
        pointers: &mut DataPointers,
    ) -> Result<()> {
        let mut shared: FxHashSet<u64> = FxHashSet::default();
        if !weak_defs.is_empty() {
            self.share(imports.local_got.as_slice(), weak_defs, &mut shared, &mut pointers.weak_binds)?;
            self.share(imports.tlv.as_slice(), weak_defs, &mut shared, &mut pointers.weak_binds)?;
        }
        if !no_pie {
            self.slide_threads(threads, &shared, &mut pointers.rebases)?;
            self.slide(local_got, &shared, &mut pointers.rebases)?;
        }
        Ok(())
    }
}

/// The imports that something binds, in the order of their first use.
#[derive(Default)]
struct UsedImports {
    symbols: Vec<NameId>,
    seen: NameSet,
}

impl UsedImports {
    fn push(&mut self, name: NameId) {
        if self.seen.insert(name) {
            self.symbols.push(name);
        }
    }

    fn bind(&mut self, pointers: Vec<NamedBind>, binds: &mut Vec<Bind>) {
        for NamedBind { name, bind } in pointers {
            self.push(name);
            binds.push(bind);
        }
    }
}

fn build_function_starts(
    par: &bald_par::Par,
    objects: &[MachoObject],
    placements: &MachoPlacements,
    sections: &[OutSec],
    base: u64,
) -> Vec<u8> {
    use rayon::prelude::*;
    // Per object in parallel; the encoder's sort then meets sorted input.
    let mut starts: Vec<macho_dyld::FunctionStart> = par
        .iter(objects)
        .enumerate()
        .flat_map_iter(|(object_index, object)| {
            (object.symbols.iter().enumerate()).filter_map(move |(symbol_index, symbol)| {
                if symbol.is_stab() || !symbol.is_defined_sect() {
                    return None;
                }
                let section_index = object.sym_sect[symbol_index].index();
                let placement = placements.get(AtomId::from_indices_unchecked(object_index, section_index))?;
                let input_section = &object.sections[section_index];
                // An empty atom (a section-start label of an empty `__text`)
                // starts no function; a patch may place it in the reserve.
                if sections[placement.out_sec.index()].flags & S_ATTR_PURE_INSTRUCTIONS == 0
                    || input_section.size == 0
                    || object.name_start(symbol) == b'L'
                {
                    return None;
                }
                // A malformed value outside its section gets no function start.
                let address = sections[placement.out_sec.index()]
                    .addr
                    .checked_add(placement.offset)?
                    .checked_add(symbol.n_value.checked_sub(input_section.addr)?)?;
                // As in ld64, a Thumb function's start carries the Thumb bit,
                // as its export does.
                Some(macho_dyld::FunctionStart::for_symbol(object.cputype, symbol, address.checked_sub(base)?))
            })
        })
        .collect();
    par.sort_unstable(&mut starts);
    macho_dyld::encode_function_starts(starts)
}

struct ChainedInput<'a> {
    planned: PlannedFixups,
    layout: &'a ImageLayout,
    text_segment: OutputSegmentId,
    base: u64,
    page: u64,
    legacy_chained: bool,
}

/// What the chained fixups need besides the relocated image's rebase
/// targets, planned while the image is relocated.
struct PlannedFixups {
    /// One per bind, in bind order, which numbers the imports.
    binds: Vec<bald_macho_chain_encoding::Fixup>,
    imports: Vec<bald_macho_chain_encoding::Import>,
    rebases: Vec<Rebase>,
    /// Every fixup's runtime offset and index (binds first, then rebases),
    /// in the order the encoder's stable sort by offset puts them.
    order: Vec<(u64, u32)>,
}

/// A segment's address and file offset; segments past the data segments
/// read as the data region.
fn segment_address(layout: &ImageLayout, text_segment: OutputSegmentId, segment: OutputSegmentId) -> (u64, u64) {
    let index = segment.index().saturating_sub(text_segment.index() + 1);
    (layout.data_segs.get(index))
        .map(|segment| (segment.vmaddr, segment.fileoff))
        .unwrap_or((layout.data_vmaddr, layout.data_fileoff))
}

fn plan_chained(
    par: &bald_par::Par,
    binds: Vec<Bind>,
    rebases: Vec<Rebase>,
    layout: &ImageLayout,
    text_segment: OutputSegmentId,
    base: u64,
) -> Result<PlannedFixups> {
    use bald_macho_chain_encoding::{Fixup, FixupKind, Import, ImportId};
    let count = binds.len() + rebases.len();
    if u32::try_from(count).is_err() {
        return Err(too_many_fixups());
    }
    let mut imports = Vec::new();
    let mut numbers: bald_name_table::KeyedMap<&[u8], ImportId> = Default::default();
    let mut bind_fixups = Vec::with_capacity(binds.len());
    let mut order: Vec<(u64, u32)> = Vec::with_capacity(count);
    for request in &binds {
        let next = imports.len();
        let name: &[u8] = &request.name;
        let import = *numbers.entry(name).or_insert(ImportId::new(next as u32));
        if import.index() == next {
            imports.push(Import { name: request.name.clone(), lib_ordinal: request.dylib_ordinal, weak: request.weak });
        }
        let offset = segment_address(layout, text_segment, request.seg).0 + request.seg_off - base;
        order.push((offset, order.len() as u32));
        bind_fixups.push(Fixup {
            offset,
            kind: FixupKind::Bind { import, addend: request.addend },
            auth: request.auth,
        });
    }
    order.extend(rebases.iter().enumerate().map(|(index, rebase)| {
        let offset = segment_address(layout, text_segment, rebase.seg).0 + rebase.seg_off - base;
        (offset, (binds.len() + index) as u32)
    }));
    par.sort_unstable(&mut order);
    Ok(PlannedFixups { binds: bind_fixups, imports, rebases, order })
}

#[cold]
fn too_many_fixups() -> anyhow::Error {
    anyhow::anyhow!("too many Mach-O chained fixups")
}

#[cold]
fn field_outside(offset: usize) -> anyhow::Error {
    anyhow::anyhow!("Mach-O rebase field at {offset:#x} is outside the output")
}

/// Where a rebase's field is in the output, which begins at `start`.
fn rebase_field(layout: &ImageLayout, text_segment: OutputSegmentId, rebase: &Rebase, start: usize) -> usize {
    let (_, segment_fileoff) = segment_address(layout, text_segment, rebase.seg);
    ((segment_fileoff + rebase.seg_off) as usize).wrapping_sub(start)
}

/// The segments of an image whose pointers are chained, in the order of its
/// load commands. The image begins at `base`, and the output at `start`.
fn chained_spans(
    layout: &ImageLayout,
    text_segment: OutputSegmentId,
    base: u64,
    start: usize,
) -> Vec<bald_macho_chain_encoding::SegmentSpan> {
    use bald_macho_chain_encoding::{FileOffset, RuntimeOffset, SegmentSpan};
    let file_offset = |offset: u64| FileOffset(offset.saturating_sub(start as u64));
    let mut spans = Vec::with_capacity(layout.data_segs.len() + 3);
    if text_segment.index() != 0 {
        spans.push(SegmentSpan { offset: RuntimeOffset(0), size: 0, file_offset: FileOffset(0) });
    }
    spans.push(SegmentSpan { offset: RuntimeOffset(0), size: layout.text_vmsize, file_offset: FileOffset(0) });
    let mut end = layout.data_fileoff;
    for segment in &layout.data_segs {
        spans.push(SegmentSpan {
            offset: RuntimeOffset(segment.vmaddr - base),
            size: segment.vmsize,
            file_offset: file_offset(segment.fileoff),
        });
        end = segment.fileoff + segment.filesize;
    }
    spans.push(SegmentSpan {
        offset: RuntimeOffset(layout.data_vmaddr - base + layout.data_vmsize),
        size: 0,
        file_offset: file_offset(end),
    });
    spans
}

fn build_chained(par: &bald_par::Par, output: &mut [u8], start: usize, input: ChainedInput<'_>) -> Result<Vec<u8>> {
    let ChainedInput { planned, layout, text_segment, base, page, legacy_chained } = input;
    let PlannedFixups { binds, imports, rebases, order } = planned;
    use bald_macho_chain_encoding::{Fixup, FixupKind};
    use rayon::prelude::*;
    // Every target must be inside the output; the first that is not, in
    // rebase order, is the error.
    for rebase in &rebases {
        let at = rebase_field(layout, text_segment, rebase, start);
        if at.checked_add(8).is_none_or(|end| end > output.len()) {
            return Err(field_outside(at.wrapping_add(start)));
        }
    }
    let image: &[u8] = output;
    let mut fixups: Vec<Fixup> = par
        .iter(&order)
        .map(|&(offset, index)| match binds.get(index as usize) {
            Some(fixup) => fixup.clone(),
            None => {
                let rebase = &rebases[index as usize - binds.len()];
                let at = rebase_field(layout, text_segment, rebase, start);
                let target = u64::from_le_bytes(image[at..at + 8].try_into().expect("an eight-byte field"));
                // Preserve an offset below the image base so the pointer
                // encoder rejects it, rather than silently pointing at the header.
                Fixup { offset, kind: FixupKind::Rebase { target: target.wrapping_sub(base) }, auth: rebase.auth }
            }
        })
        .collect();
    drop((binds, rebases, order));
    let spans = chained_spans(layout, text_segment, base, start);
    bald_macho_chained::build_for_target(
        output,
        &spans,
        &mut fixups,
        &imports,
        page,
        layout.arm64e,
        legacy_chained.then_some(base),
    )
    .map_err(anyhow::Error::msg)
}

/// The GOT slots unwind info names personalities by, which libunwind
/// authenticates on arm64e: those of the compact-unwind personality array,
/// and those `__eh_frame` CIEs reach through `ARM64_RELOC_POINTER_TO_GOT`.
fn personality_slots(
    personalities: &FxHashMap<bald_macho_names::SymbolKey, bald_macho_ids::PersonalityId>,
    imports: &Imports,
    objects: &[MachoObject<'_>],
    object_names: &ObjectNames,
) -> FxHashSet<u64> {
    let by_name = |name: &NameId| imports.got.get(name).or_else(|| imports.local_got.get(name));
    let mut slots: FxHashSet<u64> = (personalities.keys())
        .filter_map(|key| match key {
            bald_macho_names::SymbolKey::Name(name) => by_name(name),
            bald_macho_names::SymbolKey::Local(symbol) => imports.local_got_symbol.get(symbol),
        })
        .copied()
        .collect();
    for (index, object) in objects.iter().enumerate() {
        let object_id = bald_macho_ids::ObjectId::from_usize_unchecked(index);
        let frames = object.sections.iter().filter(|s| s.is_section(bald_macho_types::SectionKind::EhFrame));
        for relocation in frames.flat_map(|section| &section.relocs) {
            if !relocation.is_extern() || relocation.r_type() != bald_macho_types::ARM64_RELOC_POINTER_TO_GOT {
                continue;
            }
            let symbol = bald_macho_ids::InputSymbolId::new(
                object_id,
                bald_macho_ids::SymbolId::from_raw(relocation.symbolnum()),
            );
            let slot = imports.local_got_symbol.get(&symbol).or_else(|| by_name(&object_names.get(symbol)));
            slots.extend(slot.copied());
        }
    }
    slots
}

/// Pointer offsets and the wider arm64e import ordinal arrived in 2021: macOS
/// 12, iOS, tvOS, Mac Catalyst and simulators 15, watchOS 8, bridgeOS 6 and
/// DriverKit 21 (ld64's `version2021Fall`). Older dyld knows neither.
fn offset_chained_pointers((platform, minos, _): (u32, u32, u32)) -> bool {
    let major = match platform {
        1 => 12,
        2 | 3 | 6 | 7 | 8 => 15,
        4 | 9 => 8,
        5 => 6,
        10 => 21,
        _ => 0,
    };
    minos >= major << 16
}
