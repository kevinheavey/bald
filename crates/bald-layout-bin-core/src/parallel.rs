use crate::{BinOptions, MergePreparation};
use anyhow::Result;
use bald_elf_types::{SHF_MERGE, SHT_NOBITS};
use bald_input_storage::{LinkStorage, par_collect_ok};
use bald_input_types::{FileId, FileRef, InputSectionId};
use bald_layout_bin_chunks::{PackedClass, SecClass};
use bald_layout_bin_classify::{FileBin, Packing, PreClass, classify_file, pack_file};
use bald_layout_bin_merge_dedup::{PreDedup, record_and_dedup};
use bald_layout_bin_merge_scan::{scan_merge_sections_dispatch, scan_merge_sections_dispatch_pipelined};
use bald_layout_bin_names::{decompressed_debug_name, incremental_pad_eligible, incremental_slot};
use bald_layout_bin_script::{Contrib, apply_script_order};
use bald_layout_bin_types::BinCore;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::{DROPPED, Deletions, EH_FRAME_SEC, Placement};
use bald_layout_script_types::OutSecs;
use rayon::prelude::*;
const SEC_CACHE_BITS: u32 = 6;
const SEC_CACHE_SLOTS: usize = 1 << SEC_CACHE_BITS;

#[inline]
fn cache_slot(address: usize) -> usize {
    const MULTIPLIER: usize = (0x9E37_79B9_7F4A_7C15u64 >> (u64::BITS - usize::BITS)) as usize;
    address.wrapping_mul(MULTIPLIER) >> (usize::BITS - SEC_CACHE_BITS)
}

#[expect(clippy::too_many_arguments, reason = "the parallel phase boundary has eight independent narrow inputs")]
#[expect(clippy::wildcard_enum_match_arm)]
pub(super) fn bin<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache: bald_input_cache_state::CacheRecorder<'link>,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    opts: BinOptions<'_>,
    deletions: &Deletions,
    pre: Option<&PreClass<'link>>,
    prescanned_in: Option<MergePreparation<'_, 'link>>,
) -> Result<BinCore<'link>> {
    let execstack = opts.notes.execstack();
    let script = opts.script;
    let orphan_classes = script.map(|sc| bald_layout_script_flags::orphans::Classes::new(sc, files, discarded));
    let mut outsecs = OutSecs {
        append_descriptions: opts.script.is_some_and(|s| (s.default_precedes || s.insert().is_some()) && !s.lld),
        ..Default::default()
    };
    let bindings = bald_layout_script_types::ScriptBindings::new(opts.script);
    let mut merge_inputs = Vec::new();
    let mut property_inputs = Vec::new();
    let mut riscv_attribute_inputs = Vec::new();
    let mut priority_inputs = Vec::new();
    let mut link_order_inputs = Vec::new();
    let mut link_warnings = Vec::new();
    let packing = Packing { storage, script, fragment: opts.fragment, deletions, incremental: opts.incremental };
    let mut file_bins: Vec<&'link mut FileBin<'link>> = match pre {
        Some(p) => par_collect_ok(
            par,
            par.iter(files).enumerate().map(|(fi, obj)| {
                // pack_file indexes either the discard mask or the class table
                // for every active section. Both must fit the table we reuse below.
                let mask = discarded[fi].as_deref().map(|m| &m[..m.len().min(obj.sections.len())]);
                pack_file(&packing, FileId::from_usize_unchecked(fi), obj, p.per_file[fi], mask)
            }),
        )?,
        None => {
            let naming = opts.naming();
            par_collect_ok(
                par,
                par.iter(files).enumerate().map(|(fi, obj)| {
                    classify_file(
                        &packing,
                        FileId::from_usize_unchecked(fi),
                        obj,
                        discarded[fi].as_deref(),
                        opts.debug,
                        naming,
                    )
                }),
            )?
        }
    };
    let stack_exec = execstack.unwrap_or_else(|| file_bins.iter().any(|fb| fb.stack_exec));
    let mut maximum_file_names = 0;
    for (fi, fb) in file_bins.iter_mut().enumerate() {
        maximum_file_names = maximum_file_names.max(fb.chunks.as_slice().len());
        let file = FileId::from_usize_unchecked(fi);
        fb.merge_secs.assign(file, &mut merge_inputs);
        priority_inputs.extend(fb.priority_secs.iter().map(|&shndx| InputSectionId::new(file, shndx)));
        link_order_inputs.extend(fb.link_order_secs.iter().map(|&shndx| InputSectionId::new(file, shndx)));
        link_warnings.extend(
            fb.warning_secs
                .iter()
                .filter(|(section, _)| !discarded[fi].as_deref().is_some_and(|mask| mask[section.index()]))
                .map(|&(_, warning)| warning),
        );
    }
    if script.is_none() && bald_performance_policy::merge::PRODUCTION.reserve_outputs(maximum_file_names) {
        outsecs.secs.reserve(maximum_file_names.next_power_of_two());
        outsecs.by_name.reserve(maximum_file_names);
    }
    let mut has_eh_frame = false;
    let mut chunk_places: Vec<&'link mut [(OutputSectionId, u64)]> = Vec::with_capacity(files.len());
    let mut placed_flags = 0;
    let mut fold_chunks = |scripted: bool| -> Result<()> {
        let mut hinted = bald_layout_bin_hinted::HintedSections::new();
        let mut sec_cache = [(0usize, 0usize, OutputSectionId::from_u32(0)); SEC_CACHE_SLOTS];
        for (fi, fb) in file_bins.iter().enumerate() {
            let chunks = fb.chunks.as_slice();
            let places = storage.with_arena(|arena| arena.slice_zeroed::<(OutputSectionId, u64)>(chunks.len()));
            for (ci, c) in chunks.iter().enumerate() {
                let (name, sh_type) = (c.name(), c.sh_type());
                let key = (name.as_ptr() as usize, name.len());
                let slot = cache_slot(key.0);
                let e = &mut sec_cache[slot];
                let idx = if !scripted
                    && opts.mode.lld()
                    && let Some(name) = bald_section_hints::HintedName::from_output(name)
                {
                    hinted.section(&mut outsecs, name, c.first_flags, sh_type)
                } else if scripted && let Some(command) = c.rank.spec().and_then(|spec| bindings.command(spec, name)) {
                    outsecs.get_script_sec(name, c.first_flags, sh_type, command)
                } else if (e.0, e.1) == key && {
                    let previous = &outsecs.secs[e.2];
                    if !scripted && opts.mode.lld() {
                        previous.sh_type == sh_type
                    } else {
                        bald_layout_section_init::same_class(
                            previous.flags,
                            previous.sh_type,
                            c.first_flags,
                            sh_type,
                            opts.mode.lld(),
                        ) || script.is_none() && !opts.mode.lld() && bald_layout_section_init::default_statement(name)
                    }
                } {
                    e.2
                } else {
                    let idx = match &orphan_classes {
                        Some(classes) => classes.section(&mut outsecs, name, c.first_flags, sh_type, opts.mode.lld()),
                        None if outsecs.append_descriptions => outsecs.get_default_sec(name, c.first_flags, sh_type),
                        None if !opts.mode.lld()
                            && bald_layout_section_init::default_statement(name)
                            && outsecs.by_name.contains_key(name) =>
                        {
                            outsecs.by_name[name]
                        }
                        None => outsecs.get_sec_for(name, c.first_flags, sh_type, opts.mode.lld()),
                    };
                    *e = (key.0, key.1, idx);
                    idx
                };
                let osec = &mut outsecs.secs[idx];
                if (osec.flags ^ c.first_flags) & bald_elf_types::SHF_TLS != 0 && osec.inputs.any() {
                    return Err(bald_elf_section_contracts::tls_mismatch(&osec.name));
                }
                osec.inputs.add_ordinary();
                placed_flags |= c.wx;
                osec.flags |= c.wx & !SHF_MERGE;
                if osec.sh_type == SHT_NOBITS && sh_type != SHT_NOBITS {
                    osec.sh_type = sh_type;
                }
                osec.align = osec.align.max(c.align.get());
                let (offset, end) =
                    bald_layout_bin_serial::place(osec.size, c.align, c.size).map_err(anyhow::Error::msg)?;
                places[ci] = (idx, offset);
                osec.size = end;
            }
            chunk_places.push(places);
            has_eh_frame |= fb.has_eh_frame;
            for &shndx in fb.special_secs {
                let shndx = shndx.index();
                match fb.classes[shndx].get() {
                    SecClass::Property => {
                        property_inputs.push(InputSectionId::from_usize_unchecked(fi, shndx));
                    }
                    SecClass::RiscvAttrs => {
                        riscv_attribute_inputs.push(InputSectionId::from_usize_unchecked(fi, shndx));
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    };
    let mut fold = || match script {
        None => fold_chunks(false),
        Some(_) => fold_chunks(true),
    };
    let prescanned: Option<PreDedup<'link>> = match prescanned_in {
        Some(MergePreparation::Skip | MergePreparation::Deferred) => {
            fold()?;
            None
        }
        Some(MergePreparation::Deduplicated(ps)) => {
            // GC may have swept prescanned merge sections since. Reconciling
            // reads neither the fold's sections nor its offsets: run it
            // beside the serial fold.
            let (folded, reconciled) =
                par.join(|_| fold(), |par| ps.reconcile(par, storage, cache, files, &merge_inputs, opts.naming()));
            folded?;
            Some(reconciled?)
        }
        pipeline => {
            // Folding chunks into output sections is serial; deduplication
            // reads neither its sections nor its offsets, so it runs beside
            // the fold instead of after it.
            let (folded, deduplicated) = par.join(
                |_| fold(),
                |par| {
                    let scanned = match pipeline {
                        Some(MergePreparation::Pipeline { loaded_indices, scans }) => {
                            scan_merge_sections_dispatch_pipelined(
                                par,
                                storage,
                                cache.read(),
                                files,
                                &merge_inputs,
                                opts.mode.relocatable(),
                                loaded_indices,
                                scans,
                            )
                        }
                        _ => scan_merge_sections_dispatch(
                            par,
                            storage,
                            cache.read(),
                            files,
                            &merge_inputs,
                            opts.mode.relocatable(),
                        ),
                    };
                    record_and_dedup(par, storage, cache, files, &merge_inputs, scanned?, opts.naming())
                },
            );
            folded?;
            Some(deduplicated?)
        }
    };
    if placed_flags & SHF_MERGE != 0 {
        bald_layout_bin_types::elements::keep(files, &file_bins, &chunk_places, &mut outsecs.secs, deletions);
    }
    let gnu_text_groups = if !opts.mode.lld() && script.is_none() {
        crate::gnu_text::mask(&file_bins)
    } else if !opts.mode.lld() && bald_layout_bin_classify::gnu_text::assignment_layout(script) {
        bald_layout_bin_classify::gnu_text::DEFERRED
    } else {
        0
    };
    if gnu_text_groups & !bald_layout_bin_classify::gnu_text::DEFERRED != 0 {
        crate::gnu_text::place(&file_bins, &mut chunk_places, &mut outsecs.secs)?;
    }
    let script_plans = match script {
        None => Vec::new(),
        Some(sc) => {
            let named: rustc_hash::FxHashSet<OutputSectionId> = outsecs
                .secs
                .iter()
                .enumerate()
                .filter(|(_, o)| sc.output(&o.name).is_some())
                .map(|(i, _)| OutputSectionId::from_usize_unchecked(i))
                .collect();
            let per_file: Vec<Vec<Contrib<'link>>> = par
                .iter(files)
                .enumerate()
                .map(|(fi, obj)| {
                    let fb = &file_bins[fi];
                    let places = &chunk_places[fi];
                    let visited = fb.active_secs.map_or(fb.classes.len(), |a| a.iter().len());
                    let mut out = Vec::with_capacity(visited);
                    let mut visit = |shndx: usize| {
                        let SecClass::Normal { chunk, .. } = fb.classes[shndx].get() else {
                            return;
                        };
                        let (out_sec, _) = places[chunk.index()];
                        if !named.contains(&out_sec) {
                            return;
                        }
                        let c = &fb.chunks.as_slice()[chunk.index()];
                        let shdr = &obj.sections[shndx];
                        let (sec_size, align) = obj.section_geometry(shndx);
                        let sec_size = sec_size - deletions.total(InputSectionId::from_usize_unchecked(fi, shndx));
                        let advance =
                            if opts.incremental && incremental_pad_eligible(shdr.sh_type, shdr.sh_flags, c.name()) {
                                incremental_slot(sec_size)
                            } else {
                                sec_size
                            };
                        let name = obj.section_name(shdr);
                        out.push(Contrib {
                            out_sec,
                            rank: c.rank,
                            name: decompressed_debug_name(storage, obj, shndx, name).unwrap_or(name),
                            section: InputSectionId::from_usize_unchecked(fi, shndx),
                            align,
                            advance,
                            sh_type: shdr.sh_type,
                            merge: shdr.sh_flags & bald_elf_types::SHF_MERGE != 0,
                        });
                    };
                    match fb.active_secs {
                        Some(active) => {
                            for (shndx, _) in active.iter() {
                                visit(shndx);
                            }
                        }
                        None => {
                            for shndx in 0..fb.classes.len() {
                                visit(shndx);
                            }
                        }
                    }
                    out
                })
                .collect();
            apply_script_order(
                par,
                sc,
                &mut outsecs,
                per_file,
                opts.page_size,
                files,
                &link_order_inputs,
                (
                    (opts.mode.relocatable(), opts.mode.gold_groups()),
                    opts.mode.lld(),
                    opts.notes
                        .generated()
                        .with_properties(
                            !property_inputs.is_empty()
                                && !bald_layout_bin_names::discarded_note(script, b".note.gnu.property"),
                        )
                        .with_attributes(files, &riscv_attribute_inputs),
                ),
            )?
        }
    };
    // Each file's class table becomes its placements in place (12 bytes each;
    // untouched entries are zero, `DROPPED`).
    let placements: Vec<&'link mut [Placement]> = par
        .iter_mut(&mut file_bins)
        .enumerate()
        .map(|(fi, fb)| {
            let places = &chunk_places[fi];
            let merges = fb.merge_secs.assigned().expect("the serial fold assigned this file");
            let classes = std::mem::take(&mut fb.classes);
            let placement = |class: SecClass| match class {
                SecClass::Dropped | SecClass::Property | SecClass::RiscvAttrs => {
                    Placement { out_sec: DROPPED, offset: 0 }
                }
                SecClass::Merge(id) => Placement::merge(merges.map(id)),
                SecClass::EhFrame => Placement { out_sec: EH_FRAME_SEC, offset: 0 },
                SecClass::Normal { chunk, rel } => {
                    let (idx, base) = places[chunk.index()];
                    Placement { out_sec: idx.into(), offset: base + rel as u64 }
                }
            };
            let rewrite = |slot: &mut PackedClass| *slot = bytemuck::cast(placement(slot.get()));
            match fb.active_secs {
                Some(active) => active.iter().for_each(|(shndx, _)| {
                    rewrite(&mut classes[shndx]);
                }),
                None => (0..classes.len()).for_each(|i| rewrite(&mut classes[i])),
            }
            bytemuck::cast_slice_mut(classes)
        })
        .collect();
    let placement_candidates = (file_bins.iter())
        .map(|fb| match fb.active_secs {
            Some(bald_layout_bin_active_set::ActiveSet::Packed(words)) => Some(words),
            Some(bald_layout_bin_active_set::ActiveSet::Wide(_)) | None => None,
        })
        .collect();
    Ok(BinCore {
        outsecs,
        placements,
        placement_candidates,
        script_plans,
        merge_inputs,
        property_inputs,
        riscv_attribute_inputs,
        priority_inputs,
        link_order_inputs,
        stack_exec,
        link_warnings,
        has_eh_frame,
        gnu_text_groups,
        prescanned,
    })
}

#[test]
fn common_outputs_cannot_evict_each_other_at_any_load_address() {
    let names: &[&[u8]] =
        &[b".text", b".rodata", b".data", b".bss", b".tdata", b".tbss", b".data.rel.ro", b".gcc_except_table"];
    for (i, &name) in names.iter().enumerate() {
        let output = bald_layout_bin_names::output_name(name);
        assert_eq!(output, name);
        for &other in &names[..i] {
            let previous = bald_layout_bin_names::output_name(other);
            // Multiplication wraps, so the hash of the distance is the
            // difference of the hashes. Dropping low bits can add one
            // slot of carry. Neither result may be zero modulo the table.
            let distance = output.as_ptr().addr().wrapping_sub(previous.as_ptr().addr());
            let delta = cache_slot(distance);
            assert!((1..SEC_CACHE_SLOTS - 1).contains(&delta), "{name:?} and {other:?}");
        }
    }
}
