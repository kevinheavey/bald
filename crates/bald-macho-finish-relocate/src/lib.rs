mod tls;

use anyhow::{Context, Result, bail};
use bald_error::implementation::integer_context as int_context;
use bald_macho_core::{Arch, Def, Imports, MachoPlacements, OutSec, Placement};
use bald_macho_ids::{AtomId, InputSectionId, ObjectId, OutputSectionId, PersonalityId};
use bald_macho_input::MachoObject;
use bald_macho_known_addresses::KnownAddresses;
use bald_macho_loh::{HintInputs, apply_optimization_hints_arm64};
use bald_macho_name_map::{NameMap, NameSet};
use bald_macho_names::{ObjectNames, SymbolKey};
use bald_macho_reloc::{RelocContext, apply_relocs_arm64, apply_relocs_x86_64};
use bald_macho_types::{S_THREAD_LOCAL_REGULAR, S_THREAD_LOCAL_VARIABLES, S_THREAD_LOCAL_ZEROFILL, SECTION_TYPE};
use bald_macho_unwind::Fde;
use bald_parallel_write::image::ImageMut;
use rustc_hash::{FxHashMap, FxHashSet};
use std::ops::Range;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

#[derive(Clone, Copy)]
pub struct RelocateInput<'a> {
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
    /// The section of compact unwind records, and what goes in it.
    pub unwind: Option<UnwindInput<'a>>,
}

/// A part of the image that is final and in the output file, with its
/// code-signature page hashes.
pub struct Written {
    pub range: Range<usize>,
    pub hashes: Vec<[u8; 32]>,
}

#[cfg(unix)]
fn write_at(file: &std::fs::File, bytes: &[u8], at: u64) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::write_all_at(file, bytes, at)
}

#[cfg(not(unix))]
fn write_at(_: &std::fs::File, _: &[u8], _: u64) -> std::io::Result<()> {
    Err(std::io::Error::other("early output needs unix"))
}

/// Images from which writing takes long enough to start it early.
const LARGE: usize = 32 << 20;

/// Where the whole pages end that relocations and optimization hints alone
/// change in a large image: its code, if nothing but the load commands
/// precedes it, and the sections after it, up to the first of unwind records
/// or outside the code's segment. An image where a pointer lies there too is
/// the caller's to tell apart.
fn end_of_text(sections: &[OutSec], unwind: Option<&UnwindInput<'_>>, len: usize) -> Option<usize> {
    let text = sections.iter().find(|section| section.is_pure_text())?;
    let end = text.offset as usize + text.extent.allocated() as usize;
    let page = 1usize << bald_macho_types::CS_PAGE_SIZE_LOG2;
    let alone = !sections
        .iter()
        .any(|section| !section.zerofill && section.offset < text.offset && section.extent.allocated() != 0);
    let unwind_after = unwind.is_none_or(|unwind| sections[unwind.section.index()].offset as usize >= end);
    let end = (sections.iter().enumerate())
        .filter(|(_, section)| !section.zerofill && section.offset as usize >= end)
        .filter(|&(index, section)| {
            section.segname != text.segname
                || section.is_section(bald_macho_types::SectionKind::EhFrame)
                || unwind.is_some_and(|unwind| unwind.section.index() == index)
        })
        .map(|(_, section)| section.offset as usize)
        .min()
        .unwrap_or(end);
    // Wide padding stays a hole in the file.
    let contents = (sections.iter())
        .filter(|section| !section.zerofill)
        .map(|section| (u64::from(section.offset), section.extent.allocated()))
        .chain([(0, u64::from(text.offset))]);
    let hole = bald_macho_linkedit::padding_holes(contents.collect(), len as u64).first().map(|hole| hole.start);
    let end = hole.map_or(end, |hole| end.min(hole as usize));
    (len >= LARGE && alone && unwind_after).then_some(end / page * page)
}

/// Write the rest of what `relocate` made final and wrote a part of, while
/// `finish` runs on what follows and its offset. Without
/// `written`, `finish` gets the whole image.
pub fn write_code<T: Send>(
    par: &bald_par::Par,
    output: &mut [u8],
    early: Option<(&std::fs::File, usize)>,
    written: Option<Written>,
    input: &RelocateInput<'_>,
    finish: impl FnOnce(&bald_par::Par, &mut [u8], usize) -> T + Send,
) -> (Option<Written>, T) {
    let end = end_of_text(input.sections, input.unwind.as_ref(), output.len());
    let (Some((file, _)), Some(mut written), Some(end)) = (early, written, end) else {
        return (None, finish(par, output, 0));
    };
    let (code, rest) = output.split_at_mut(end);
    let more = &code[written.range.end..];
    let (wrote, (hashes, finished)) = par.join(
        |_| write_at(file, more, written.range.end as u64),
        |par| par.join(|par| bald_macho_sign::paired_page_hashes(par, more), |par| finish(par, rest, end)),
    );
    // What cannot be written now fails again later.
    let written = wrote.is_ok().then(|| {
        written.hashes.extend(hashes);
        written.range.end = end;
        written
    });
    (written, finished)
}

/// Relocate the image, `output`. With `early`, the output file and where in it
/// the image is final but for the relocations, about half of the image is
/// written while the rest is relocated. The compact unwind records, which only
/// read the image's `__eh_frame`, are made meanwhile too.
pub fn relocate(
    par: &bald_par::Par,
    output: &mut [u8],
    early: Option<(&std::fs::File, usize)>,
    input: &RelocateInput<'_>,
) -> Result<Option<Written>> {
    let &RelocateInput {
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
    let mut written = None;
    let mut unwind = Ok(None);
    let eh_frame = (sections.iter())
        .find(|section| section.is_section(bald_macho_types::SectionKind::EhFrame) && !section.zerofill)
        .filter(|_| input.unwind.is_some());
    let frames = eh_frame
        .map_or(0..0, |section| section.offset as usize..section.offset as usize + section.extent.allocated() as usize);
    assert!(frames.start <= frames.end && frames.end <= output.len(), "__eh_frame placed outside the image");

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
            // SAFETY: each section is one job below. No placement holds the
            // thunks, and the hints of the atoms leave them alone.
            islands: unsafe { bald_macho_thunks::Islands::new(view) },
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
        let hints = (optimize_hints && arch == Arch::Arm64).then(|| {
            let weak_slots: FxHashSet<u64> = (imports.local_got.iter())
                .filter(|(name, _)| weak_defs.contains(name))
                .map(|(_, &address)| address)
                .collect();
            (rebased_got.iter().copied()).filter(|address| !weak_slots.contains(address)).collect::<FxHashSet<u64>>()
        });
        let start_of =
            |placement: Placement| sections[placement.out_sec.index()].offset as usize + placement.offset as usize;
        let relocate_job = |&(object_index, section_index, placement): &(ObjectId, InputSectionId, Placement)| {
            let object = &objects[object_index.index()];
            let bytes = object.section_bytes(&object.sections[section_index.index()]);
            let start = start_of(placement);
            let range = start..start + bytes.len();
            assert!(range.start <= range.end && range.end <= view.len(), "section placed outside the image");
            // SAFETY: the range is in bounds, and folded atoms were left
            // out, so every job's placement is its own.
            let output = unsafe { view.range(range) };
            // Applying an atom's relocations costs less than proving and
            // replaying a retained result.
            output.copy_from_slice(bytes);
            match arch {
                Arch::Arm64 => apply_relocs_arm64(output, &context, object_index, section_index, placement),
                Arch::X86_64 => apply_relocs_x86_64(output, &context, object_index, section_index, placement),
                Arch::Arm => {
                    // SAFETY: only interworking veneers go through this
                    // handle. No placement holds them, and each has one writer.
                    let mut image = unsafe { ImageMut::from_shared(view) };
                    bald_macho_reloc::arm::apply(output, &mut image, &context, object_index, section_index, placement)
                }
            }
            .err()
            .map(|error| ((object_index, section_index), error))
        };
        // Relocates the atoms that the output holds from an offset in `within`
        // on, and improves their code. Jobs are in input order: a later error
        // may stop work to its right, but must not cancel an earlier job.
        let run = |par: &bald_par::Par, within: std::ops::Range<usize>| {
            let is_frames = within == frames;
            let failure = (par.iter(&jobs))
                .filter(|&&(_, _, placement)| {
                    let start = start_of(placement);
                    within.contains(&start) && (is_frames || !frames.contains(&start))
                })
                .find_map_first(relocate_job);
            if failure.is_none()
                && let Some(rebased_slots) = &hints
            {
                let within = within.start as u64..within.end as u64;
                let inputs = HintInputs { out_secs: sections, placements, rebased_slots, within };
                // SAFETY: these atoms are relocated, no other run has them,
                // and the GOT is not relocated.
                unsafe { apply_optimization_hints_arm64(par, view, &inputs, objects, folds) };
            }
            failure
        };
        let half = early.filter(|_| thunks.is_empty()).and_then(|(file, start)| {
            let page = 1usize << bald_macho_types::CS_PAGE_SIZE_LOG2;
            let end =
                ((start + view.len()) / 2 / page * page).min(end_of_text(sections, input.unwind.as_ref(), view.len())?);
            (end > start).then_some((file, start..end))
        });
        let frames_failure = if frames.is_empty() { None } else { run(par, frames.clone()) };
        if let Some(section) = eh_frame {
            // SAFETY: every atom in the section is done, and nothing else
            // reads it yet.
            pad_frames(unsafe { view.range(frames.clone()) }, section);
        }
        // SAFETY: no other run writes there, now that its atoms are done.
        let frame_bytes: &[u8] = unsafe { view.range(frames.clone()) };
        let unwind = &mut unwind;
        let make_unwind = |par: &bald_par::Par| *unwind = unwind_info(par, eh_frame, frame_bytes, input);
        let failure = match half {
            None => par.join(|par| run(par, 0..usize::MAX), make_unwind).0,
            Some((file, half)) => {
                let first = run(par, 0..half.end);
                // SAFETY: every atom that starts before the end is done,
                // and nothing else writes there.
                let bytes: &[u8] = unsafe { view.range(half.clone()) };
                let (wrote, (hashes, second)) = par.join(
                    |_| write_at(file, bytes, half.start as u64),
                    |par| {
                        par.join(
                            |par| bald_macho_sign::paired_page_hashes(par, bytes),
                            |par| par.join(|par| run(par, half.end..usize::MAX), make_unwind).0,
                        )
                    },
                );
                // What cannot be written now fails again later.
                written = wrote.is_ok().then_some(Written { range: half, hashes });
                [first, second].into_iter().flatten().min_by_key(|&(atom, _)| atom)
            }
        };
        let failure = [frames_failure, failure].into_iter().flatten().min_by_key(|&(atom, _)| atom);
        // Its errors come before any other's, and a failure leaves later
        // relocations unseen.
        if failure.is_some() || thread_local.load(Relaxed) {
            tls::check(par, &context, &jobs, arch)?;
        }
        if let Some(error) = overflows.into_error(failure, objects, demangle, error_limit) {
            return Err(error);
        }
    }

    if let Some((at, records)) = unwind? {
        output
            .get_mut(at..at + records.len())
            .context("Mach-O unwind output range exceeds the image")?
            .copy_from_slice(&records);
    }
    if arch.is_64() {
        rewrite_tls_descriptor_offsets::<{ size_of::<[u64; 3]>() }>(output, sections, objects)?;
    } else {
        rewrite_tls_descriptor_offsets::<{ size_of::<[u32; 3]>() }>(output, sections, objects)?;
    }
    Ok(written)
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

#[derive(Clone, Copy)]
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

/// An incremental image leaves slack after each object's frames: pad it so
/// walking the section reaches the frames past it.
fn pad_frames(bytes: &mut [u8], section: &OutSec) {
    if section.parts.len() > 1 {
        let mut starts: Vec<usize> = section.parts.iter().map(|&(_, offset)| offset as usize).collect();
        starts.sort_unstable();
        starts.dedup();
        bald_macho_unwind::pad_contribution_gaps(bytes, &starts);
    }
}

/// The compact unwind records and their file offset. `frames` is the
/// relocated `__eh_frame`: `pc_begin` means nothing before.
fn unwind_info(
    par: &bald_par::Par,
    eh_frame: Option<&OutSec>,
    frames: &[u8],
    input: &RelocateInput<'_>,
) -> Result<Option<(usize, Vec<u8>)>> {
    let Some(UnwindInput { section, personality_indices, base, compressed }) = input.unwind else {
        return Ok(None);
    };
    let fde_offsets = eh_frame.map_or_else(Vec::new, |section| fde_offsets(par, frames, section));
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
    let records = bald_macho_unwind_write::unwind_info(
        par,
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
    )?;
    let offset = usize::try_from(input.sections[section.index()].offset)
        .map_err(|e| int_context(e, "Mach-O unwind output offset exceeds usize"))?;
    Ok(Some((offset, records)))
}
