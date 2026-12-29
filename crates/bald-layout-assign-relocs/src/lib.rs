mod aarch64;
mod i386;
mod ppc64_tls;
pub mod script_fields;
mod tls_calls;

use anyhow::Result;
use bald_x86_got_relax::{GotReach, GotUse, classify_gotpcrel_for, gotpcrel_reach};
use rustc_hash::FxHashMap;

use bald_elf_abi::{Rela, Sym};
use bald_elf_types::{
    Arch, EM_X86_64, R_RISCV_CALL, R_RISCV_CALL_PLT, R_RISCV_JAL, R_RISCV_RVC_JUMP, R_X86_64_PC32, SHF_ALLOC,
    SHF_EXECINSTR, SHT_RELA, STB_LOCAL, STT_SECTION,
};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileId, FileRef, InputSectionId, InputSymbolId, ObjectFile, SymbolId};
use bald_layout_emit_relocs::ordered::Records;
use bald_layout_merge_types::{FragMap, OutputSection, OutputSectionId};
use bald_layout_placement::{DROPPED, Deletions, MERGE_SEC, Placement};
use bald_layout_types::{OutputRelocationPlan, OutputRelocationSection, SymChunk};
use bald_resolve_types::Resolution;
use bald_riscv_encoding::AbsolutePairs;

pub struct EmitRelocInputs<'a, 'link> {
    pub storage: &'link LinkStorage,
    pub files: &'a [FileRef<'link>],
    pub resolution: &'a Resolution<'link>,
    pub deletions: &'a Deletions,
    pub eh: (Option<OutputSectionId>, &'a bald_layout_script_types::EhFrames),
    pub emit_reloc_secs: &'a [OutputRelocationPlan],
    pub emit_symtab: bool,
    pub outsecs: &'a [OutputSection],
    pub order: &'a [OutputSectionId],
    pub sec_shndx: &'a [u32],
    pub local_chunks: &'a [SymChunk<'link>],
    pub local_idxs: &'a [&'link [u32]],
    /// Per resolved global: 0 absent from `.symtab`, 1 global, 2 made local
    /// (written first among the global records).
    pub global_present: &'a [u8],
    /// Output insertion order, or empty for resolution order.
    pub global_order: &'a [usize],
    pub placements: &'a [&'link mut [Placement]],
    /// --icf: folded copies, whose records `plan_sections_with_pool` left out.
    pub icf_folded: &'a bald_folded_sections::FoldedSections,
    pub merge: &'a [FragMap<'link>],
    pub values: &'a [&'link [bald_input_types::SymbolValue]],
    pub symbol_flags: &'a [&'link [u8]],
    pub global_flags: &'a [u8],
    pub iplt: (&'a bald_iplt_table::IpltTable, Option<OutputSectionId>),
    pub x86_relax: bool,
    pub lld: bool,
    pub pic: bool,
    pub shared: bool,
    pub tp_addr: u64,
    pub call_nop_suffix: bool,
}

#[derive(Default)]
pub struct EmitRelocOutput<'link> {
    pub emit_relocs: Vec<OutputRelocationSection>,
    pub section_syms: Option<Vec<(Sym, &'link [u8])>>,
}

pub fn build<'link>(par: &bald_par::Par, inputs: EmitRelocInputs<'_, 'link>) -> Result<EmitRelocOutput<'link>> {
    let EmitRelocInputs {
        storage: _,
        files,
        resolution,
        deletions,
        emit_reloc_secs,
        eh,
        emit_symtab,
        outsecs,
        order,
        sec_shndx,
        local_chunks,
        local_idxs,
        global_present,
        global_order,
        placements,
        icf_folded,
        merge,
        values,
        symbol_flags,
        global_flags,
        iplt,
        x86_relax,
        lld,
        pic,
        shared,
        tp_addr,
        call_nop_suffix,
    } = inputs;
    if emit_reloc_secs.is_empty() || !emit_symtab {
        return Ok(EmitRelocOutput::default());
    }

    // Default merged inputs use fragment maps instead of hosted input bits.
    // This table is needed only after opting into retained relocations.
    let mut merged_sections = vec![false; if lld { outsecs.len() } else { 0 }];
    if lld {
        for map in merge {
            merged_sections[map.outsec.index()] = true;
        }
    }
    let n_file_locals: usize = local_chunks.iter().map(|c| c.len()).sum();
    // One STT_SECTION local per output section, in section-header order —
    // minus the relocation sections this flag is creating, which ld does
    // not name either and no record points at.
    let named_sec = |section: OutputSectionId| {
        let osec = &outsecs[section];
        (!lld || osec.inputs.any() || merged_sections[section.index()] || eh.0 == Some(section))
            && (osec.sh_type != SHT_RELA || osec.flags & SHF_ALLOC != 0)
    };
    let section_syms: Vec<(Sym, &'link [u8])> = order
        .iter()
        .filter(|&&i| named_sec(i))
        .map(|&i| {
            let (shndx, index) = bald_layout_placement::symbol_section(sec_shndx[i.index()]);
            (
                Sym {
                    st_name: index,
                    st_info: (STB_LOCAL << 4) | STT_SECTION,
                    st_other: 0,
                    st_shndx: shndx,
                    st_value: outsecs[i].addr,
                    st_size: 0,
                },
                // Readers derive the section name from st_shndx.
                b"".as_slice(),
            )
        })
        .collect();
    // outsec index -> its section symbol's index in the output table.
    let mut section_sym: Vec<u32> = vec![0; outsecs.len()];
    for (k, &i) in order.iter().filter(|&&i| named_sec(i)).enumerate() {
        section_sym[i.index()] = (1 + n_file_locals + k) as u32;
    }
    // gidx -> its slot among the globals, which follow every local.
    let first_global_out = (1 + n_file_locals + section_syms.len()) as u32;
    let mut global_sym: Vec<u32> = vec![0; resolution.globals.len()];
    let mut local_slot = 0u32;
    let mut slot = global_present.iter().filter(|&&present| present == 2).count() as u32;
    let indices = global_order.iter().copied().chain(0..if global_order.is_empty() { global_present.len() } else { 0 });
    for gidx in indices {
        let present = global_present[gidx];
        match present {
            1 => {
                global_sym[gidx] = first_global_out + slot;
                slot += 1;
            }
            2 => {
                global_sym[gidx] = first_global_out + local_slot;
                local_slot += 1;
            }
            _ => {}
        }
    }
    // file -> the base of its locals, for the binary search below.
    let mut local_base = Vec::with_capacity(local_chunks.len());
    let mut at = 1u32;
    for chunk in local_chunks {
        local_base.push(at);
        at += chunk.len() as u32;
    }
    let slot_of: FxHashMap<_, usize> =
        emit_reloc_secs.iter().enumerate().map(|(slot, plan)| (plan.target, slot)).collect();
    // A script that hosts the rebuilt `.eh_frame` in another output section
    // relocates that host: find it by the address it gave the frames.
    let eh_slot = eh.0.and_then(|eh| {
        let at = outsecs[eh].addr;
        emit_reloc_secs.iter().position(|plan| {
            let host = &outsecs[plan.target];
            plan.target != eh && host.addr <= at && at < host.addr + host.size.max(1)
        })
    });
    let slot_of = &slot_of;
    let sections = |fi: usize| {
        placements[fi].iter().enumerate().filter_map(move |(shndx, p)| {
            let (out, rebuilt) = p.out_sec.relocation_target(eh.0)?;
            let slot = slot_of.get(&out).copied().or(eh_slot.filter(|_| rebuilt))?;
            let input = InputSectionId::from_usize_unchecked(fi, shndx);
            (!icf_folded.contains(&input)).then_some((shndx, p, out, rebuilt, slot, input))
        })
    };
    let count = |fi: usize, row: &mut [usize]| -> Result<()> {
        for (shndx, _, _, rebuilt, slot, input) in sections(fi) {
            let removed = deletions.section(input);
            row[slot] += if !rebuilt && removed.is_none() {
                files[fi].relocation_count(shndx)
            } else {
                let mut mapped = bald_layout_emit_relocs::frames::offsets(eh.1, input);
                files[fi]
                    .relas_for(shndx)?
                    .iter()
                    .filter(|r| {
                        removed.is_none_or(|d| d.emits_record(r.r_offset)) && (!rebuilt || mapped(r.r_offset).is_some())
                    })
                    .count()
            };
        }
        Ok(())
    };
    let emit_relocs =
        bald_layout_emit_relocs::ordered::tables(par, emit_reloc_secs, files.len(), count, |par, fi, buckets| {
            let obj = &files[fi];
            let got2 = if obj.e_machine == bald_elf_types::EM_PPC {
                obj.sections
                    .iter()
                    .position(|section| obj.section_name(section) == b".got2")
                    .and_then(|index| placements[fi].get(index))
                    .map_or(0, |p| p.offset as i64)
            } else {
                0
            };
            for (shndx, p, output_section, rebuilt, slot, input) in sections(fi) {
                let sec_addr = outsecs[output_section].addr;
                let unallocated = obj.sections[shndx].sh_flags & bald_elf_types::SHF_ALLOC == 0;
                // Relaxation moved this section's bytes about: a surviving
                // record points at where its instruction ended up, and a
                // record whose instruction is gone is dropped.
                let sec_dels = deletions.section(input);
                let legacy = bald_layout_placement::legacy::Array::for_section(
                    obj,
                    input.section(),
                    &outsecs[output_section],
                    lld,
                )?;
                let relas = obj.relas_for(shndx)?;
                // A partial link can concentrate millions of debug relocations in
                // one file. Split tables whose records need no neighboring state.
                let independent = unallocated && obj.e_machine == EM_X86_64 && !rebuilt && sec_dels.is_none();
                // Preserve errors from reading the site for relaxation.
                let simple = independent
                    && legacy.is_none()
                    && deletions.is_empty()
                    && relas.len() >= 64
                    && obj.section_bytes(shndx).is_ok();
                let emit = |range: std::ops::Range<usize>, output: &mut Records<'_>| -> Result<()> {
                    let mut frame_offset = bald_layout_emit_relocs::frames::offsets(eh.1, input);
                    let mut relative_fields = bald_eh_frame_policy::ConvertedFields::new(shndx);
                    let mut lui_pairs = None;
                    let mut ppc64_tls = ppc64_tls::Records::default();
                    let fast = simple.then(|| bald_layout_emit_relocs::debug::SectionReferences {
                        obj,
                        placements: placements[fi],
                        section_sym: &section_sym,
                        merge,
                        base: sec_addr + p.offset,
                    });
                    let mut records = relas.slice(range.clone()).iter().enumerate();
                    loop {
                        let next = match &fast {
                            Some(fast) => fast.write_until_other(&mut records, output),
                            None => records.next(),
                        };
                        let Some((i, rela)) = next else {
                            break;
                        };
                        let relocation_index = range.start + i;
                        if sec_dels.is_some_and(|sd| !sd.emits_record(rela.r_offset)) {
                            continue;
                        }
                        let mapped = if rebuilt {
                            let Some(mapped) = frame_offset(rela.r_offset) else {
                                continue;
                            };
                            mapped
                        } else {
                            rela.r_offset
                        };
                        let r_offset = match sec_dels {
                            Some(sd) => sd.remap(rela.r_offset.into()).get(),
                            None => mapped,
                        };
                        let mut r_offset = legacy.as_ref().map_or(r_offset, |array| array.offset(r_offset));
                        // A call whose `jalr` relaxation removed is a `jal` now.
                        let mut rtype = match rela.rtype() {
                            R_RISCV_CALL | R_RISCV_CALL_PLT
                                if sec_dels.is_some_and(|sd| sd.deleted_at(rela.r_offset + 2)) =>
                            {
                                R_RISCV_RVC_JUMP
                            }
                            R_RISCV_CALL | R_RISCV_CALL_PLT
                                if sec_dels.is_some_and(|sd| sd.deleted_at(rela.r_offset + 4)) =>
                            {
                                R_RISCV_JAL
                            }
                            t => t,
                        };
                        let undefined_weak = |symbol: usize| {
                            symbol.checked_sub(obj.first_global).is_some_and(|global| {
                                let global = resolution.file_globals[fi][global];
                                resolution.globals[global.index()].is_unbound_weak(resolution.values.get(global))
                            })
                        };
                        let rela = bald_riscv_emit_relocs::record(
                            (AbsolutePairs { rv64: !obj.elf32, pic, lld }, undefined_weak),
                            obj,
                            (shndx, relas),
                            rela,
                            (values[fi], symbol_flags[fi], sec_dels, sec_addr + p.offset),
                            &mut lui_pairs,
                            &mut rtype,
                        );
                        let symbol = SymbolId::from_u32(rela.sym());
                        let si = symbol.index();
                        // Non-alloc (debug) relocations are exempt from parse-time
                        // symbol validation; check here.
                        if si >= obj.symbols.len() {
                            anyhow::bail!("{}: relocation references bad symbol index {si}", obj.name);
                        }
                        // A non-allocated section's reference to a discarded
                        // section is cleared, and its record made NONE, as ld
                        // does; a global counts once nothing else defined it.
                        let discarded_common = unallocated && si >= obj.first_global && {
                            let gidx = resolution.file_globals[fi][si - obj.first_global];
                            matches!(
                                resolution.globals[gidx.index()].def,
                                bald_resolve_types::Definition::DiscardedCommon { .. }
                            )
                        };
                        let discarded = discarded_common
                            || (unallocated
                                && si != 0
                                && obj
                                    .sym_real_section(si)
                                    .and_then(|t| placements[fi].get(t.index()))
                                    .is_some_and(|tp| tp.out_sec == DROPPED)
                                && (si < obj.first_global || {
                                    let gidx = resolution.file_globals[fi][si - obj.first_global];
                                    resolution.globals[gidx.index()].value(resolution.values.get(gidx)) == Some(0)
                                }));
                        if discarded
                            || rebuilt
                                && pic
                                && !lld
                                && Arch::from_header(obj.e_machine, obj.elf32, obj.big_endian, obj.e_flags)
                                    .and_then(|arch| bald_output_eh_reloc::kind::<true>(arch, rtype, lld))
                                    .is_some_and(|kind| kind.absolute())
                                && relative_fields.contains(obj, rela, resolution, resolution.file_globals[fi])?
                        {
                            output.push(Rela { r_offset: sec_addr + p.offset + r_offset, r_info: 0, r_addend: 0 });
                            continue;
                        }
                        // An executable's traditional TLS rewrite consumes its call.
                        if obj.e_machine == bald_elf_types::EM_AARCH64
                            && !shared
                            && matches!(rtype, bald_elf_types::R_AARCH64_CALL26 | bald_elf_types::R_AARCH64_JUMP26)
                            && tls_calls::consumed(obj, relas.get(relocation_index.wrapping_sub(1)), rela)
                        {
                            output.push(Rela { r_offset: sec_addr + p.offset + r_offset, r_info: 0, r_addend: 0 });
                            continue;
                        }
                        if obj.e_machine == bald_elf_types::EM_PPC64 && !lld && !shared {
                            let bound = si.checked_sub(obj.first_global).is_some_and(|at| {
                                global_flags[resolution.file_globals[fi][at].index()] & bald_reloc_scan::GF_INTERPOSABLE
                                    != 0
                            });
                            if let Some(rewritten) =
                                ppc64_tls.rewrite(obj, relas, relocation_index, bound, obj.section_bytes(shndx)?)
                            {
                                rtype = rewritten.kind;
                                r_offset = r_offset.wrapping_add(rewritten.offset.wrapping_sub(rela.r_offset));
                                if rewritten.consumed || rewritten.module {
                                    output.push(Rela {
                                        r_offset: sec_addr + p.offset + r_offset,
                                        r_info: u64::from(rtype),
                                        r_addend: if rewritten.module {
                                            tp_addr.wrapping_add(0x1000) as i64
                                        } else {
                                            0
                                        },
                                    });
                                    continue;
                                }
                            }
                        }
                        let mut addend = rela.r_addend;
                        let mut relaxed_ifunc = None;
                        // GNU's non-PIC ELFv2 global entry takes `.TOC.` itself
                        // (`lis r2,.TOC.@ha`), and its records say so.
                        if obj.e_machine == bald_elf_types::EM_PPC64
                            && !lld
                            && !pic
                            && !shared
                            && obj.e_flags & 3 != 1
                            && matches!(rtype, bald_elf_ppc64::R_PPC64_REL16_HA | bald_elf_ppc64::R_PPC64_REL16_LO)
                        {
                            let toc =
                                |at: u32| obj.symbols.get(at as usize).is_some_and(|t| obj.sym_name(t) == b".TOC.");
                            let bytes = obj.section_bytes(shndx)?;
                            let rewritten = if obj.big_endian {
                                bald_ppc64_toc_setup::rewritten::<bald_elf_ppc64::V2Be>(
                                    bytes,
                                    *relas,
                                    relocation_index,
                                    toc,
                                )
                            } else {
                                bald_ppc64_toc_setup::rewritten::<bald_elf_ppc64::V2>(
                                    bytes,
                                    *relas,
                                    relocation_index,
                                    toc,
                                )
                            };
                            if rewritten {
                                rtype = if rtype == bald_elf_ppc64::R_PPC64_REL16_HA {
                                    bald_elf_ppc64::R_PPC64_ADDR16_HA
                                } else {
                                    bald_elf_ppc64::R_PPC64_ADDR16_LO
                                };
                                addend = 0;
                            }
                        }
                        if obj.e_machine == bald_elf_types::EM_386
                            && !lld
                            && !unallocated
                            && rtype == bald_elf_types::R_386_GOT32X
                        {
                            let global = si
                                .checked_sub(obj.first_global)
                                .map(|at| global_flags[resolution.file_globals[fi][at].index()]);
                            (rtype, r_offset, addend) = i386::retained(
                                obj,
                                input.section(),
                                symbol,
                                &rela,
                                (rtype, r_offset, addend),
                                (pic, call_nop_suffix),
                                global,
                            )?;
                        }
                        // GNU ld and ld.lld alike name the relaxed instruction's
                        // relocation (LLD #162610).
                        if obj.e_machine == EM_X86_64 && x86_relax {
                            use bald_reloc_scan::{absolute_global, gotpcrel_relaxable};
                            let global = si
                                .checked_sub(obj.first_global)
                                .map(|index| global_flags[resolution.file_globals[fi][index].index()]);
                            if gotpcrel_relaxable(global, &obj.symbols[si], pic, true) {
                                let kind = classify_gotpcrel_for(
                                    rtype,
                                    obj.section_bytes(shndx)?,
                                    rela.r_offset,
                                    addend,
                                    obj.sections[shndx].sh_flags & SHF_EXECINSTR != 0,
                                    lld,
                                );
                                if kind != GotUse::Slot {
                                    let absolute = global.map_or_else(|| obj.symbols[si].is_abs(), absolute_global);
                                    let target = if si < obj.first_global {
                                        bald_got_key::GotTarget::Local(
                                            FileId::from_usize_unchecked(fi),
                                            SymbolId::from_usize_unchecked(si),
                                        )
                                    } else {
                                        bald_got_key::GotTarget::global(
                                            resolution.file_globals[fi][si - obj.first_global],
                                        )
                                    };
                                    let stub = iplt.1.and_then(|section| {
                                        iplt.0
                                            .slots
                                            .get(&target)
                                            .map(|slot| (section, slot.byte_offset(bald_layout_types::IPLT_ENTRY_SIZE)))
                                    });
                                    let symbol = stub.map_or_else(
                                        || values[fi][si].get(symbol_flags[fi][si]).unwrap_or(0),
                                        |(section, offset)| outsecs[section].addr + offset,
                                    ) as i64;
                                    match gotpcrel_reach::<0>(
                                        kind,
                                        rtype,
                                        pic,
                                        absolute || !lld,
                                        (symbol, addend, (sec_addr + p.offset + r_offset) as i64),
                                    ) {
                                        GotReach::PcRelative => {
                                            rtype = R_X86_64_PC32;
                                            relaxed_ifunc = stub;
                                            if kind == GotUse::RelaxJumpToDirect
                                                || kind == GotUse::RelaxCallToDirect && call_nop_suffix
                                            {
                                                r_offset -= 1;
                                            }
                                        }
                                        GotReach::Immediate(_) => {
                                            rtype = if matches!(
                                                kind,
                                                GotUse::RelaxMov32ToLea | GotUse::RelaxAlu32ToImmediate
                                            ) {
                                                bald_elf_types::R_X86_64_32
                                            } else {
                                                bald_elf_types::R_X86_64_32S
                                            };
                                            addend = 0;
                                        }
                                        GotReach::Slot => {}
                                    }
                                }
                            }
                        }
                        if obj.e_machine == bald_elf_types::EM_AARCH64 && lld && x86_relax && si != 0 {
                            let value = values[fi][si]
                                .get(symbol_flags[fi][si])
                                .filter(|&value| value != 0 || !obj.symbols[si].is_undef());
                            let place = (sec_addr + p.offset + r_offset) as i64;
                            let bytes = obj.section_bytes(shndx)?;
                            match aarch64::relaxed_type(relas, relocation_index, bytes, value.map(|v| v as i64), place)
                            {
                                Some(bald_elf_types::R_AARCH64_NONE) => {
                                    output.push(Rela { r_offset: place as u64, r_info: 0, r_addend: 0 });
                                    continue;
                                }
                                Some(relaxed) => rtype = relaxed,
                                None => {}
                            }
                        }
                        let (sym, extra) = if si == 0 {
                            (0, 0)
                        } else if si < obj.first_global {
                            let local = &obj.symbols[si];
                            let size = bald_reloc::size_site(Arch::from_machine(obj.e_machine).unwrap(), rtype);
                            let target = obj.sym_real_section(si).and_then(|t| placements[fi].get(t.index()));
                            // Where a reference into a merged section ended up:
                            // the fragment map answers it, and the record names
                            // the output section plus that offset.
                            let merged = |in_off: i64| -> Option<(u32, i64)> {
                                let tp = target?;
                                let fm = &merge[tp.merge_map().index()];
                                let addr = fm.map_addr(outsecs, in_off.max(0) as u64).ok()?;
                                Some((section_sym[fm.outsec.index()], addr as i64 - outsecs[fm.outsec].addr as i64))
                            };
                            let in_merge = target.is_some_and(|tp| tp.out_sec == MERGE_SEC);
                            let plain = target.filter(|tp| tp.out_sec.output_section().is_some());
                            if local.sym_type() == STT_SECTION && size {
                                (
                                    0,
                                    bald_reloc::symbol_size(
                                        files,
                                        obj,
                                        resolution,
                                        InputSymbolId::from_usize_unchecked(fi, si),
                                        Some(deletions),
                                    ) as i64,
                                )
                            } else if target.is_some_and(|tp| tp.out_sec == bald_layout_placement::EH_FRAME_SEC)
                                && let Some(section) = eh.0
                            {
                                // Value assignment already translated the label,
                                // including empty inputs and deduplicated records.
                                // Retain the applied S+A arithmetic in the record.
                                (
                                    section_sym[section.index()],
                                    values[fi][si].resolved_value().wrapping_sub(outsecs[section].addr) as i64,
                                )
                            } else if local.sym_type() == STT_SECTION {
                                if in_merge {
                                    // A section symbol's addend is the offset into
                                    // the section, so the mapping consumes it.
                                    match merged((local.st_value as i64).wrapping_add(rela.r_addend)) {
                                        Some((sym, off)) => (sym, off.wrapping_sub(rela.r_addend)),
                                        None => (0, 0),
                                    }
                                } else {
                                    match plain {
                                        Some(tp) => {
                                            let input = InputSectionId::new(
                                                FileId::from_usize_unchecked(fi),
                                                obj.sym_real_section(si).unwrap(),
                                            );
                                            let bias = x86_branch_bias(obj, shndx, &rela)?;
                                            let addend =
                                                deletions.remap_addend(input, local.st_value, rela.r_addend, bias);
                                            (
                                                section_sym[tp.out_sec.output_index()],
                                                (tp.offset as i64)
                                                    .wrapping_add(
                                                        deletions.remap(input, local.st_value.into()).get() as i64
                                                    )
                                                    .wrapping_add(addend)
                                                    .wrapping_sub(rela.r_addend),
                                            )
                                        }
                                        None => (0, 0),
                                    }
                                }
                            } else {
                                // A local that survived into the symbol table keeps
                                // its name; otherwise describe it by section/offset.
                                match local_idxs.get(fi).and_then(|idxs| idxs.binary_search(&(si as u32)).ok()) {
                                    Some(pos) => (local_base[fi] + pos as u32, 0),
                                    None if size => (
                                        0,
                                        bald_reloc::symbol_size(
                                            files,
                                            obj,
                                            resolution,
                                            InputSymbolId::from_usize_unchecked(fi, si),
                                            Some(deletions),
                                        ) as i64,
                                    ),
                                    None if in_merge => merged(local.st_value as i64).unwrap_or((0, 0)),
                                    None => match plain {
                                        Some(tp) => (
                                            section_sym[tp.out_sec.output_index()],
                                            (tp.offset
                                                + deletions
                                                    .remap(
                                                        InputSectionId::from_usize_unchecked(
                                                            fi,
                                                            obj.sym_shndx(si) as usize,
                                                        ),
                                                        local.st_value.into(),
                                                    )
                                                    .get()) as i64,
                                        ),
                                        None => (0, 0),
                                    },
                                }
                            }
                        } else {
                            let gidx = resolution.file_globals[fi][si - obj.first_global];
                            (global_sym[gidx.index()], 0)
                        };
                        let (sym, extra) = relaxed_ifunc
                            .map_or((sym, extra), |(section, offset)| (section_sym[section.index()], offset as i64));
                        output.push(Rela {
                            r_offset: sec_addr + p.offset + r_offset,
                            r_info: ((sym as u64) << 32) | rtype as u64,
                            // SH-4 keeps most addends in the relocated word.
                            r_addend: if obj.e_machine == Arch::Sh4.e_machine() {
                                bald_elf_sh4::record_addend(rtype, addend, addend.wrapping_add(extra))
                            } else {
                                addend.wrapping_add(extra).wrapping_add(
                                    if obj.e_machine == bald_elf_types::EM_PPC
                                        && bald_elf_ppc32::got2_relative(rtype, addend)
                                    {
                                        got2
                                    } else {
                                        0
                                    },
                                )
                            },
                        });
                    }
                    Ok(())
                };
                const CHUNK: usize = 16 * 1024;
                if independent && relas.len() >= 4 * CHUNK && rayon::current_num_threads() > 1 {
                    buckets[slot].independent(par, relas.len(), CHUNK, emit)?;
                } else {
                    emit(0..relas.len(), &mut buckets[slot])?;
                }
            }
            Ok(())
        })?;
    Ok(EmitRelocOutput { emit_relocs, section_syms: Some(section_syms) })
}

/// The bias `remap_addend` applies for an x86-64 relocation: 4 for the
/// displacement of a call or jump, which is relative to the field's end.
fn x86_branch_bias(obj: &ObjectFile, shndx: usize, rela: &Rela) -> Result<i64> {
    if obj.e_machine != EM_X86_64 {
        return Ok(0);
    }
    let offset = rela.r_offset as usize;
    let bytes = obj.section_bytes(shndx)?;
    let branch =
        bald_output_apply_util::x86_branch_for_deletions(rela.rtype(), obj.sections[shndx].sh_flags, bytes, offset);
    Ok(if branch { 4 } else { 0 })
}
