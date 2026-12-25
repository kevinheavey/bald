mod tls;

use anyhow::{Context, Result, bail};
use bald_error::implementation::integer_context as int_context;
use bald_macho_core::{Arch, Def, Imports, MachoPlacements, OutSec, Placement};
use bald_macho_ids::{AtomId, InputSectionId, ObjectId, OutputSectionId, PersonalityId};
use bald_macho_input::MachoObject;
use bald_macho_known_addresses::KnownAddresses;
use bald_macho_loh::apply_optimization_hints_arm64;
use bald_macho_name_map::{NameMap, NameSet};
use bald_macho_names::{ObjectNames, SymbolKey};
use bald_macho_reloc::{RelocContext, apply_relocs_arm64, apply_relocs_x86_64};
use bald_macho_types::{S_THREAD_LOCAL_REGULAR, S_THREAD_LOCAL_VARIABLES, S_THREAD_LOCAL_ZEROFILL, SECTION_TYPE};
use bald_macho_unwind::Fde;
use bald_parallel_write::image::ImageMut;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

pub struct RelocateInput<'a> {
    pub output: &'a mut [u8],
    pub sections: &'a [OutSec],
    pub placements: &'a MachoPlacements,
    pub objects: &'a [MachoObject<'a>],
    pub folds: &'a bald_macho_atoms::Folds,
    pub object_names: &'a ObjectNames,
    pub globals: &'a NameMap<Def>,
    pub imports: &'a Imports,
    pub arch: Arch,
    pub optimize_hints: bool,
    pub demangle: bool,
    /// Out-of-range relocations reported before the rest are counted (0 for all).
    pub error_limit: usize,
    /// Exported weak definitions dyld may coalesce; their local GOT slots
    /// are weak-bound.
    pub weak_defs: &'a NameSet,
    /// The local GOT slots that hold a rebased image address (never an
    /// absolute value); only loads through these may be relaxed.
    pub rebased_got: &'a [u64],
    pub thunks: &'a bald_macho_thunks::BranchThunks,
    /// Full links write compact unwind records after applying the relocations.
    pub unwind: Option<UnwindInput<'a>>,
}

pub fn relocate(par: &bald_par::Par, input: RelocateInput<'_>) -> Result<()> {
    let RelocateInput {
        sections,
        placements,
        objects,
        folds,
        object_names,
        globals,
        imports,
        arch,
        optimize_hints,
        demangle,
        error_limit,
        weak_defs,
        rebased_got,
        thunks,
        ..
    } = input;
    let output = &mut *input.output;

    // Each job copies and patches only its own input section's output range,
    // so the jobs can share the image while retaining disjoint writes.
    {
        use rayon::prelude::*;
        let view = bald_parallel_write::SharedMut::new(&mut *output);
        let jobs: Vec<(ObjectId, InputSectionId, Placement)> = par
            .iter(objects)
            .enumerate()
            .flat_map_iter(|(object_index, object)| {
                object.sections.iter().enumerate().filter_map(move |(section_index, section)| {
                    let atom = AtomId::from_indices_unchecked(object_index, section_index);
                    let placement = placements.get(atom)?;
                    if sections[placement.out_sec.index()].zerofill || section.relocs.is_empty() {
                        return None;
                    }
                    // A folded atom shares its representative's bytes and must
                    // not schedule a second writer for that range.
                    if folds.contains_key(&atom) {
                        return None;
                    }
                    Some((
                        ObjectId::from_usize_unchecked(object_index),
                        InputSectionId::from_usize_unchecked(section_index),
                        placement,
                    ))
                })
            })
            .collect();
        let section_index = bald_macho_reloc_target::SectionIndex::new(objects);
        let overflows = bald_macho_symbol_errors::places::Overflows::default();
        let known = (arch != Arch::Arm).then(|| KnownAddresses::new(par, sections, placements, objects, globals));
        let thread_local = AtomicBool::new(false);
        let context = RelocContext {
            sections: &section_index,
            out_secs: sections,
            placements,
            objects,
            object_names,
            globals,
            imports,
            demangle,
            overflows: &overflows,
            thunks,
            known: known.as_ref(),
            thread_local: &thread_local,
        };
        // Validate shared descriptors once, before any parallel relocation
        // work. Slotless operands validate their own definition.
        for name in imports.tlv.keys() {
            if let Some(&definition) = globals.get(name)
                && !context.is_tlv_definition(definition)
            {
                // The first object naming the symbol names both in the error.
                for (oi, object) in objects.iter().enumerate() {
                    for symbol in 0..object.symbols.len() {
                        let symbol = bald_macho_ids::InputSymbolId::from_indices_unchecked(oi, symbol);
                        if object_names.get(symbol) == *name {
                            context.validate_tlv(symbol.object(), symbol.symbol())?;
                        }
                    }
                }
                anyhow::bail!("TLV relocation requires a thread-local definition");
            }
        }
        for symbol in imports.tlv_symbol.keys() {
            context.validate_tlv(symbol.object(), symbol.symbol())?;
        }
        check_tlv_got(&context)?;
        if known.is_none() {
            tls::check(par, &context, &jobs, arch)?;
        }
        // Jobs are in input order. A later error may stop work to its
        // right, but must not cancel an earlier job still being relocated.
        let failure = par.iter(&jobs).find_map_first(|&(object_index, section_index, placement)| {
            let object = &objects[object_index.index()];
            let bytes = object.section_bytes(&object.sections[section_index.index()]);
            let start = sections[placement.out_sec.index()].offset as usize + placement.offset as usize;
            let range = start..start + bytes.len();
            assert!(range.start <= range.end && range.end <= view.len(), "section placed outside the image");
            // SAFETY: the range is in bounds, and folded atoms were left
            // out, so every job's placement is its own.
            let output = unsafe { view.range(range) };
            // Applying an atom's relocations costs less than proving and
            // replaying a retained result.
            output.copy_from_slice(bytes);
            // SAFETY: only branch thunks and interworking veneers go through
            // this handle. No placement holds them, and each has one writer.
            let mut image = unsafe { ImageMut::from_shared(view) };
            match arch {
                Arch::Arm64 => apply_relocs_arm64(output, &mut image, &context, object_index, section_index, placement),
                Arch::X86_64 => apply_relocs_x86_64(output, &context, object_index, section_index, placement),
                Arch::Arm => {
                    bald_macho_reloc::arm::apply(output, &mut image, &context, object_index, section_index, placement)
                }
            }
            .err()
            .map(|error| ((object_index, section_index), error))
        });
        // Its errors come before any other's, and a failure leaves later
        // relocations unseen.
        if failure.is_some() || thread_local.load(Relaxed) {
            tls::check(par, &context, &jobs, arch)?;
        }
        if let Some(error) = overflows.into_error(failure, objects, demangle, error_limit) {
            return Err(error);
        }
    }

    if optimize_hints && arch == Arch::Arm64 {
        // A folded code atom is placed at its representative, where
        // another object's hints also write.
        let shared: FxHashSet<AtomId> = (folds.iter())
            .filter(|(atom, _)| objects[atom.object().index()].sections[atom.section().index()].is_code())
            .flat_map(|(&atom, &representative)| [atom, representative])
            .collect();
        let weak_slots: FxHashSet<u64> = (imports.local_got.iter())
            .filter(|(name, _)| weak_defs.contains(name))
            .map(|(_, &address)| address)
            .collect();
        let rebased_slots: FxHashSet<u64> =
            (rebased_got.iter().copied()).filter(|address| !weak_slots.contains(address)).collect();
        apply_optimization_hints_arm64(par, output, sections, placements, objects, &rebased_slots, &shared);
    }
    if arch.is_64() {
        rewrite_tls_descriptor_offsets::<{ size_of::<[u64; 3]>() }>(output, sections, objects)?;
    } else {
        rewrite_tls_descriptor_offsets::<{ size_of::<[u32; 3]>() }>(output, sections, objects)?;
    }
    write_unwind(par, input)
}

/// A local GOT slot cannot stand for a thread-local variable: lld refuses
/// a GOT load of one ("GOT_LOAD relocation requires that symbol _tv not be
/// thread-local"), and the slot would hold the descriptor's address. Only an
/// image with descriptors looks at its local slots.
fn check_tlv_got(context: &RelocContext<'_>) -> Result<()> {
    let RelocContext { out_secs: sections, objects, object_names, globals, imports, .. } = *context;
    if !sections.iter().any(|section| section.flags & SECTION_TYPE == S_THREAD_LOCAL_VARIABLES) {
        return Ok(());
    }
    let is_tlv = |object: ObjectId, section: InputSectionId| {
        objects[object.index()].sections[section.index()].sect_type() == S_THREAD_LOCAL_VARIABLES
    };
    let by_name = (imports.local_got.keys())
        .filter_map(|&name| match globals.get(&name) {
            Some(&Def::Section { obj, sect, .. }) if is_tlv(obj, sect) => Some((name, obj)),
            _ => None,
        })
        .min()
        .and_then(|(name, object)| {
            // Error path only: find the defining object's symbol of the name.
            (0..objects[object.index()].symbols.len()).find_map(|symbol| {
                let id =
                    bald_macho_ids::InputSymbolId::new(object, bald_macho_ids::SymbolId::from_usize_unchecked(symbol));
                (object_names.get(id) == name).then_some((object.index(), symbol))
            })
        });
    let by_symbol = (imports.local_got_symbol.keys())
        .filter(|id| {
            let object = &objects[id.object().index()];
            object.symbols[id.symbol().index()].is_defined_sect()
                && is_tlv(id.object(), object.sym_sect[id.symbol().index()])
        })
        .min()
        .map(|id| (id.object().index(), id.symbol().index()));
    if let Some((object, symbol)) = by_name.or(by_symbol) {
        let object = &objects[object];
        bail!(
            "{}: GOT relocation requires that symbol {} not be thread-local",
            object.name,
            String::from_utf8_lossy(object.sym_name(&object.symbols[symbol]))
        );
    }
    Ok(())
}

/// Convert each TLS descriptor's linked address into an offset in the TLS
/// template, rejecting foreign sections that overlap that template.
/// The descriptor is three target pointers. Its stride also fixes the field width.
fn rewrite_tls_descriptor_offsets<const RECORD: usize>(
    output: &mut [u8],
    sections: &[OutSec],
    objects: &[MachoObject],
) -> Result<()> {
    let pointer = const {
        assert!(matches!(RECORD, 12 | 24));
        RECORD / 3
    };
    if !sections.iter().any(|section| section.flags & SECTION_TYPE == S_THREAD_LOCAL_VARIABLES) {
        return Ok(());
    }
    let tls_span = sections
        .iter()
        .filter_map(|section| {
            matches!(section.flags & SECTION_TYPE, S_THREAD_LOCAL_REGULAR | S_THREAD_LOCAL_ZEROFILL)
                .then_some((section.addr, section.addr + section.extent.allocated()))
        })
        .reduce(|(left_base, left_end), (right_base, right_end)| (left_base.min(right_base), left_end.max(right_end)));
    let Some((tls_base, tls_end)) = tls_span else {
        return Ok(());
    };
    if let Some(section) = sections.iter().find(|section| {
        section.extent.allocated() > 0
            && !matches!(section.flags & SECTION_TYPE, S_THREAD_LOCAL_REGULAR | S_THREAD_LOCAL_ZEROFILL)
            && section.addr < tls_end
            && section.addr + section.extent.allocated() > tls_base
    }) {
        bail!(
            "{},{} lies inside the thread-local span {:#x}..{:#x} — dyld copies \
             that span into every thread's TLS block, so a variable past it \
             would read this section's bytes",
            section.segname,
            section.sectname,
            tls_base,
            tls_end
        );
    }

    for descriptors in sections.iter().filter(|section| section.flags & SECTION_TYPE == S_THREAD_LOCAL_VARIABLES) {
        // Records start at each input's placement: alignment may pad
        // between inputs, so the section is not one array of them.
        let whole = [(0, descriptors.extent.allocated())];
        let inputs: Vec<(u64, u64)> = if descriptors.parts.is_empty() {
            whole.to_vec()
        } else {
            (descriptors.parts.iter())
                .map(|&(atom, at)| (at, objects[atom.object().index()].sections[atom.section().index()].size))
                .collect()
        };
        for (at, size) in inputs {
            let offset = usize::try_from(u64::from(descriptors.offset) + at)?;
            let end = offset
                .checked_add(usize::try_from(size)?)
                .filter(|&end| end <= output.len())
                .context("Mach-O TLS descriptor section is outside the output")?;
            let (records, partial) = output[offset..end].as_chunks_mut::<RECORD>();
            // A tlv_descriptor is { thunk, key, offset }: three pointer-sized words.
            for record in records {
                let field = &mut record[2 * pointer..];
                let mut word = [0u8; 8];
                word[..pointer].copy_from_slice(field);
                let value = u64::from_le_bytes(word);
                // A zero-sized variable may start where the template ends.
                if value >= tls_base && value <= tls_end {
                    field.copy_from_slice(&(value - tls_base).to_le_bytes()[..pointer]);
                }
            }
            if !partial.is_empty() {
                bail!("Mach-O TLS descriptor section has a partial descriptor");
            }
        }
    }
    Ok(())
}

pub struct UnwindInput<'a> {
    pub section: OutputSectionId,
    pub personality_indices: &'a FxHashMap<SymbolKey, PersonalityId>,
    pub base: u64,
    /// Compressed pages, which only a link that will not be patched takes.
    pub compressed: bool,
}

/// Each FDE in the output `__eh_frame`, by function address, the last FDE
/// winning for an address. Every input's part starts a run of whole
/// records, so the parts are read in parallel.
fn fde_offsets(par: &bald_par::Par, bytes: &[u8], section: &OutSec) -> Vec<Fde> {
    use rayon::prelude::*;
    let mut starts: Vec<usize> =
        (section.parts.iter()).map(|&(_, offset)| offset as usize).filter(|&offset| offset < bytes.len()).collect();
    starts.sort_unstable();
    starts.dedup();
    if starts.first() != Some(&0) {
        starts.insert(0, 0);
    }
    let mut all: Vec<Fde> = par
        .into_iter(0..starts.len())
        .flat_map_iter(|run| {
            let start = starts[run];
            let end = starts.get(run + 1).copied().unwrap_or(bytes.len());
            bald_macho_unwind::fde_offsets(&bytes[start..end], section.addr + start as u64)
                .into_iter()
                .map(move |fde| Fde { offset: fde.offset + start as u32, ..fde })
        })
        .collect();
    // A larger offset is later in section order. Sort it first at equal
    // addresses so deduplication keeps each address's last FDE, and one of
    // a function with code over an empty function's.
    par.sort_unstable_by_key(&mut all, |fde| (fde.address, fde.length == 0, std::cmp::Reverse(fde.offset)));
    all.dedup_by_key(|fde| fde.address);
    all
}

fn write_unwind(par: &bald_par::Par, input: RelocateInput<'_>) -> Result<()> {
    let Some(UnwindInput { section, personality_indices, base, compressed }) = input.unwind else {
        return Ok(());
    };
    // An incremental image leaves slack after each object's frames: pad it
    // so walking the section reaches the frames past it.
    if let Some(section) = (input.sections.iter())
        .find(|section| section.is_section(bald_macho_types::SectionKind::EhFrame) && !section.zerofill)
        .filter(|section| section.parts.len() > 1)
    {
        let mut starts: Vec<usize> = section.parts.iter().map(|&(_, offset)| offset as usize).collect();
        starts.sort_unstable();
        starts.dedup();
        let offset = section.offset as usize;
        if let Some(bytes) = input.output.get_mut(offset..offset.saturating_add(section.extent.allocated() as usize)) {
            bald_macho_unwind::pad_contribution_gaps(bytes, &starts);
        }
    }
    // pc_begin is meaningful only after relocation, so read FDEs from the
    // output __eh_frame section rather than the original objects.
    let fde_offsets: Vec<Fde> = input
        .sections
        .iter()
        .find(|section| section.is_section(bald_macho_types::SectionKind::EhFrame) && !section.zerofill)
        .map(|section| -> Result<_> {
            let offset = usize::try_from(section.offset)
                .map_err(|e| int_context(e, "Mach-O __eh_frame offset exceeds usize"))?;
            let size = usize::try_from(section.extent.allocated())
                .map_err(|e| int_context(e, "Mach-O __eh_frame size exceeds usize"))?;
            let end = offset.checked_add(size).context("Mach-O __eh_frame range overflows usize")?;
            let bytes = input.output.get(offset..end).context("Mach-O __eh_frame range exceeds the image")?;
            Ok(fde_offsets(par, bytes, section))
        })
        .transpose()?
        .unwrap_or_default();
    // An incremental image keeps room after each function: up to the next
    // atom, but for the branch thunks right after some.
    let islands: FxHashSet<AtomId> = input.thunks.islands().collect();
    let ordered: Vec<bool> = (input.sections.iter())
        .map(|section| !compressed && section.parts.is_sorted_by_key(|&(_, offset)| offset))
        .collect();
    let room_end = |atom: AtomId| {
        let placement = input.placements.get(atom).filter(|placement| ordered[placement.out_sec.index()])?;
        let section = &input.sections[placement.out_sec.index()];
        let next = section.parts.partition_point(|&(_, offset)| offset <= placement.offset);
        let &(_, offset) = section.parts.get(next).filter(|_| !islands.contains(&atom))?;
        section.addr.checked_add(offset)
    };
    bald_macho_unwind_write::write_unwind_info(
        par,
        input.output,
        &bald_macho_unwind_write::UnwindInfoInputs {
            arch: input.arch.as_64().context("compact unwind requires a 64-bit target")?,
            unwind_sec: section,
            out_secs: input.sections,
            placements: input.placements,
            objects: input.objects,
            imports: input.imports,
            object_names: input.object_names,
            personality_indices,
            globals: input.globals,
            fde_offsets: &fde_offsets,
            base,
            folds: Some(input.folds),
            compressed,
            room_end: (!compressed).then_some(&room_end),
        },
    )
}
