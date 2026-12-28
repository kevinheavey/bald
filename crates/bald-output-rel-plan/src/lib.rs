use anyhow::{Context, Result, bail};
use bald_elf_abi::{Rela, Sym};
use bald_elf_types::{
    EM_LOONGARCH, EM_PPC, EM_PPC64, EM_SH, R_X86_64_NONE, SHF_ALLOC, SHF_GROUP, SHN_LORESERVE, SHN_XINDEX, SHT_GROUP,
    STT_SECTION,
};
use bald_error::implementation::integer_context as integer;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, GlobalId, InputSectionId, ObjectFile};
use bald_layout_bin_types::Bin;
use bald_layout_placement::{DROPPED, MERGE_SEC};
use bald_layout_script_state::ScriptSymbols;
use bald_output_rel_metadata::symbol_bounds::{add_u64, symbol_index};
use bald_output_rel_metadata::{SymbolOptions, SymbolSection as SecIdx};
use bald_output_rel_symbols::{Inputs, Symbols};
use bald_resolve_types::{Definition, Resolution};
use rustc_hash::FxHashSet;
pub struct GroupPlan {
    pub sig_sym: u32,
    pub flags: u32,
    pub members: Vec<u32>,
    pub rela_members: Vec<usize>,
}
pub struct RelPlan {
    pub n_groups: usize,
    pub n_content: usize,
    pub n_hidden: u32,
    pub shndx_of: Vec<u32>,
    pub syms: Vec<Sym>,
    pub strtab: Vec<u8>,
    pub first_global: u32,
    pub groups: Vec<GroupPlan>,
    /// Each content section's `SHF_GROUP`: whether one of `groups` has it.
    pub group_flags: Vec<u64>,
    pub out_relas: Vec<Vec<Rela>>,
    pub sym_xindex: Option<Vec<u32>>,
    pub tombstones: Vec<(usize, u64, u32, u64)>,
}
impl RelPlan {
    pub fn n_headers(&self) -> usize {
        self.n_content - self.n_hidden as usize
    }
    /// The output sections in the order of their headers, which their
    /// contents follow. Hidden ones come first.
    pub fn file_order(&self) -> Vec<usize> {
        let mut order: Vec<usize> = (0..self.n_content).collect();
        order.sort_by_key(|&index| self.shndx_of[index]);
        order
    }
}
#[cfg(target_pointer_width = "64")]
const _: [(); 216] = [(); std::mem::size_of::<RelPlan>()];
/// Whether GNU ld lets a section refer to discarded code: debugging and unwind
/// sections, and those a PowerPC object's functions share, where it drops the
/// entries of discarded COMDAT ones. These are the TOC and ELFv1 `.opd`
/// (`ppc64_elf_action_discarded`), `.got2` and `.fixup` (`ppc_elf_action_discarded`).
fn gnu_ignored_in(obj: &ObjectFile<'_>, section: usize) -> bool {
    let name = obj.section_name(&obj.sections[section]);
    bald_output_apply_routing::discarded::gnu_ignored(name)
        || bald_output_apply_routing::opd_tombstone(obj, section)
        || matches!((obj.e_machine, name), (EM_PPC64, b".toc" | b".toc1") | (EM_PPC, b".got2" | b".fixup"))
}

/// The symbol of each output section.
struct SectionSymbols<'a> {
    /// The section indices, where they do not just follow the output's order.
    renumbered: Option<&'a [u32]>,
    n_groups: u32,
}
impl SectionSymbols<'_> {
    // Most relocations of a link need one, and the compiler left some of the
    // calls out of line.
    #[inline(always)]
    fn get(&self, output_section: u32) -> Result<u32> {
        if self.renumbered.is_some() {
            return self.get_renumbered(output_section);
        }
        output_section.checked_add(1).context("relocatable section-symbol index exceeds u32")
    }

    #[cold]
    fn get_renumbered(&self, output_section: u32) -> Result<u32> {
        (self.renumbered.and_then(|indices| indices.get(output_section as usize)))
            .and_then(|index| index.checked_sub(self.n_groups))
            .filter(|index| *index != 0)
            .context("relocation refers to a hidden output section")
    }
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn plan<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    bin: &Bin<'link>,
    symbols: (Option<ScriptSymbols<'_>>, Option<GlobalId>),
    settings: (SymbolOptions<'_>, &[bald_elf_partial_align::Padding], &bald_layout_placement::Deletions),
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<(RelPlan, Option<(u64, u8)>)> {
    // Other machines have no markers that need care, and checking for them cost
    // each relocation of an x86-64 `-r` link 1% of the link.
    let markers = files.iter().any(|obj| matches!(obj.e_machine, EM_SH | EM_LOONGARCH));
    let plan = match (settings.0.lld, markers) {
        (true, false) => plan_for::<true, false>,
        (false, false) => plan_for::<false, false>,
        (true, true) => plan_for::<true, true>,
        (false, true) => plan_for::<false, true>,
    };
    plan(par, storage, files, resolution, bin, symbols, settings, reuse)
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn plan_for<'link, const LLD: bool, const MARKERS: bool>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    bin: &Bin<'link>,
    (script_symbols, entry): (Option<ScriptSymbols<'_>>, Option<GlobalId>),
    (options, alignment_padding, deletions): (
        SymbolOptions<'_>,
        &[bald_elf_partial_align::Padding],
        &bald_layout_placement::Deletions,
    ),
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<(RelPlan, Option<(u64, u8)>)> {
    let outsecs = &bin.outsecs.secs;
    let placements = &bin.placements;
    bald_output_rel_policy::validate(par, files, bin, deletions)?;
    // Record discarded signatures during the group scan, rather than scanning
    // every section header again for each local symbol.
    let file_groups = bald_output_rel_symbols::groups(par, storage, files, bin, options.force_group_allocation)?;
    let n_groups = file_groups.iter().try_fold(0usize, |count, groups| {
        count.checked_add(groups.surviving.len()).context("relocatable COMDAT-group count overflows usize")
    })?;
    let n_content = outsecs.len();
    let first_section = n_groups
        .checked_add(1)
        .and_then(|index| u32::try_from(index).ok())
        .context("relocatable output section index exceeds u32")?;
    let _last_section = n_groups
        .checked_add(n_content)
        .and_then(|index| u32::try_from(index).ok())
        .context("relocatable output section index exceeds u32")?;
    let hidden = bald_output_rel_metadata::hidden_sections(bin);
    let shndx_of: Vec<u32> = if !bin.script_aux.order().is_empty() {
        let mut indices = vec![0; n_content];
        let mut next = first_section;
        for section in bin.script_aux.order().iter() {
            if !hidden.get(section.index()).copied().unwrap_or(false) {
                indices[section.index()] = next;
                next += 1;
            }
        }
        indices
    } else if hidden.is_empty() {
        (0..n_content).map(|index| first_section + index as u32).collect()
    } else {
        let mut next = first_section;
        (0..n_content)
            .map(|index| {
                if hidden.get(index).copied().unwrap_or(false) {
                    0
                } else {
                    let section = next;
                    next = next.saturating_add(1);
                    section
                }
            })
            .collect()
    };
    let n_headers = if hidden.is_empty() && bin.script_aux.order().is_empty() {
        n_content
    } else {
        shndx_of.iter().filter(|index| **index != 0).count()
    };
    let section_symbols = SectionSymbols {
        renumbered: (!hidden.is_empty() || !bin.script_aux.order().is_empty()).then_some(&shndx_of),
        n_groups: n_groups as u32,
    };
    let symbol_capacity =
        (n_headers + 1).checked_next_power_of_two().context("relocatable section-symbol capacity exceeds usize")?;
    let mut symbols = Symbols::with_capacity(symbol_capacity);
    for shndx in first_section..first_section + n_headers as u32 {
        symbols.push_section(shndx);
    }
    let retained_names = options.retain.map(|names| names.iter().map(Vec::as_slice).collect::<FxHashSet<_>>());
    let survivors = bald_comdat_twins::placed::Survivors::default();
    let inputs = Inputs { files, resolution, bin, options, deletions, shndx_of: &shndx_of, groups: &file_groups };
    let local_map =
        bald_output_rel_symbols::locals::<LLD>(par, inputs, retained_names.as_ref(), &survivors, &mut symbols)?;
    let mut first_global = symbol_index(symbols.syms.len())?;
    let retained =
        bald_output_rel_policy::retained_globals(files, resolution, bin, deletions, retained_names.as_ref(), |file| {
            &file_groups[file].surviving
        })?;
    let globals =
        bald_output_rel_symbols::globals::<LLD>(par, inputs, (script_symbols, entry), &retained, &mut symbols)?;
    let (mut global_map, script_locals, filtered_entry) = (globals.map, globals.script_locals, globals.filtered_entry);
    let Symbols { mut syms, secs: mut sym_sec, mut strtab } = symbols;
    let entry_record = filtered_entry.or_else(|| {
        let symbol = *global_map.get(entry?.index())? as usize;
        (symbol != 0).then(|| (sym_sec[symbol], syms[symbol].st_value, syms[symbol].st_info))
    });
    let base = |index| shndx_of.iter().position(|&s| s == index).map(|i| outsecs[i].addr);
    let entry_value = entry_record.and_then(|(sec, value, info)| Some((sec.entry_address(value, LLD, base)?, info)));
    if script_locals || !resolution.rejected_symbols.is_empty() {
        let start = first_global as usize;
        let locals: Vec<_> = (start..syms.len()).filter(|&i| syms[i].binding() == bald_elf_types::STB_LOCAL).collect();
        if !locals.is_empty() {
            let order: Vec<_> = locals
                .iter()
                .copied()
                .chain((start..syms.len()).filter(|&i| syms[i].binding() != bald_elf_types::STB_LOCAL))
                .collect();
            let old_syms = syms[start..].to_vec();
            let old_sections = sym_sec[start..].to_vec();
            let mut remap = vec![0; syms.len()];
            for (offset, old) in order.into_iter().enumerate() {
                syms[start + offset] = old_syms[old - start];
                sym_sec[start + offset] = old_sections[old - start];
                remap[old] = symbol_index(start + offset)?;
            }
            for id in &mut global_map {
                if *id as usize >= start {
                    *id = remap[*id as usize];
                }
            }
            first_global = symbol_index(start + locals.len())?;
        }
    }
    bald_output_rel_metadata::registers::preserve(
        files,
        resolution,
        &mut syms,
        &mut sym_sec,
        &mut strtab,
        &mut global_map,
    )?;
    // Group records: signature symbol + member header indices. The
    // members' relocation sections join their group (a later link that
    // discards a duplicate group must discard those too); their header
    // indices are assigned below once the rela tables exist.
    let mut groups: Vec<GroupPlan> = Vec::new();
    let mut group_flags = vec![0; n_content];
    for (fi, obj) in files.iter().enumerate() {
        let object_groups = file_groups.get(fi).context("relocatable group plan is missing an input file")?;
        for &gsec in &object_groups.surviving {
            let content = obj.group_content(storage, gsec.index())?;
            let mut members = Vec::new();
            let mut rela_members = Vec::new();
            let mut seen = FxHashSet::default();
            for &m in content.members {
                let p = placements[fi]
                    .get(m.index())
                    .with_context(|| format!("{}: COMDAT group references missing section {}", obj.name, m.index()))?;
                if p.out_sec == DROPPED {
                    continue;
                }
                let output_index = p.out_sec.output_index();
                let member = *shndx_of
                    .get(output_index)
                    .with_context(|| format!("{}: COMDAT group references output section {output_index}", obj.name))?;
                if members.len() < 8 {
                    if members.contains(&member) {
                        continue;
                    }
                } else {
                    if seen.is_empty() {
                        seen.extend(members.iter().copied());
                    }
                    if !seen.insert(member) {
                        continue;
                    }
                }
                members.push(member);
                rela_members.push(output_index);
            }
            bald_output_rel_policy::dedup_group_members(&mut members);
            bald_output_rel_policy::dedup_group_members(&mut rela_members);
            let group_header = obj
                .sections
                .get(gsec.index())
                .with_context(|| format!("{}: missing COMDAT group section {}", obj.name, gsec.index()))?;
            let si = group_header.sh_info as usize;
            // A symbol of the group section itself was copied with the locals.
            let names_group = si < obj.symbols.len()
                && obj.sym_real_section(si).is_some_and(|s| obj.sections[s.index()].sh_type == SHT_GROUP);
            let sig_sym = if !names_group && obj.symbols.get(si).is_some_and(|s| s.sym_type() == STT_SECTION) {
                let section = obj.sym_real_section(si).context("group signature has no input section")?;
                let placement = placements[fi]
                    .get(section.index())
                    .context("group signature references a missing input section")?;
                let output = placement.out_sec.output_section().context("group signature section was discarded")?;
                section_symbols.get(output.index() as u32)?
            } else if si >= obj.first_global {
                let global = resolution
                    .file_globals
                    .get(fi)
                    .and_then(|globals| globals.get(si - obj.first_global))
                    .with_context(|| format!("{}: COMDAT group references missing global symbol {si}", obj.name))?;
                *global_map
                    .get(global.index())
                    .with_context(|| format!("{}: COMDAT group has unmapped global symbol {si}", obj.name))?
            } else {
                let signature = local_map
                    .get(fi)
                    .and_then(|symbols| symbols.get(si))
                    .copied()
                    .with_context(|| format!("{}: COMDAT group references missing local symbol {si}", obj.name))?;
                // ld.lld's own `-r -x` writes groups without a signature.
                if signature == 0 && si != 0 {
                    bail!("{}: COMDAT group signature symbol {si} was discarded", obj.name);
                }
                if names_group {
                    sym_sec[signature as usize] = SecIdx::Real(symbol_index(groups.len() + 1)?);
                }
                signature
            };
            rela_members.iter().for_each(|&output| group_flags[output] = SHF_GROUP);
            groups.push(GroupPlan { sig_sym, flags: content.flags, members, rela_members });
        }
    }
    // Every symbol exists, so the encoding is decidable. A real index at or
    // past SHN_LORESERVE becomes SHN_XINDEX with the true value in the
    // parallel .symtab_shndx table; reserved values are written as they are.
    let needs_xindex = sym_sec.iter().any(|s| matches!(s, SecIdx::Real(i) if *i >= SHN_LORESERVE as u32));
    for (sym, sec) in syms.iter_mut().zip(&sym_sec) {
        sym.st_shndx = match *sec {
            SecIdx::Reserved(v) => v,
            SecIdx::Real(i) if i >= SHN_LORESERVE as u32 => SHN_XINDEX,
            SecIdx::Real(i) => {
                u16::try_from(i).map_err(|e| integer(e, "relocatable symbol section index exceeds u16"))?
            }
        };
    }
    // Rewrite relocations into per-output-section tables.
    //
    // A reference into a COMDAT copy that lost its election still has a
    // surviving twin, and in a relocatable link that twin is where the
    // reference belongs: the debug info holding it is still in the output,
    // only its target moved. Neutralizing instead is a final link's rule.
    // A group member's twin is the same-named, same-sized member of the
    // kept copy of its own group, as GNU ld picks it; by name alone, a
    // `.debug_macro` import would land in the first file's main unit. Other
    // sections (legacy linkonce) carry their key in their name.
    // Built on the first miss only, since most links discard nothing.
    let compressed = bald_elf_partial_align::compressed(files);
    let tables = bald_output_rel_policy::rewrite(
        par,
        files,
        bin,
        alignment_padding,
        deletions,
        reuse.is_none(),
        |fi, shndx, got2, records, tombstones| {
            let obj = files[fi];
            let p = &placements[fi][shndx];
            // The placement table was checked to match the section table.
            let input_section = &obj.sections[shndx];
            // Offsets in a compressed section are into its decompressed
            // contents (the gABI's rule).
            let (input_size, _) = obj.section_geometry(shndx);
            let input_id = InputSectionId::from_usize_unchecked(fi, shndx);
            let output = &outsecs[p.out_sec.output_index()];
            let legacy = bald_layout_placement::legacy::Array::for_section(obj, input_id.section(), output, LLD)?;
            let mut sizes = bald_elf_partial_align::Sizes::new(obj, compressed);
            for rela in obj.relas_for(shndx)? {
                let rela = sizes.keep(rela);
                if deletions.section(input_id).is_some_and(|ranges| ranges.erased(rela.r_offset)) {
                    continue;
                }
                // SH relaxation markers describe boundaries, including the
                // end of a section; they do not name a field to write there.
                let marker = MARKERS && obj.e_machine == EM_SH && bald_elf_sh4::relaxation_marker(rela.rtype());
                let end_marker = marker && rela.r_offset == input_size;
                if rela.rtype() != R_X86_64_NONE && rela.r_offset >= input_size && !end_marker {
                    bail!(
                        "{}: relocation offset {:#x} is outside section {} of size {:#x}",
                        obj.name,
                        { rela.r_offset },
                        String::from_utf8_lossy(obj.section_name(input_section)),
                        input_size
                    );
                }
                let si = bald_input_types::SymbolId::from_u32(rela.sym()).index();
                // Non-alloc (debug) relocations are exempt from parse-time
                // symbol validation; check here.
                let Some(sym) = obj.symbols.get(si) else {
                    bail!("{}: relocation references bad symbol index {si}", obj.name);
                };
                // `None` neutralizes a reference to discarded code.
                let discarded_local = si != 0
                    && si < obj.first_global
                    && obj
                        .sym_real_section(si)
                        .is_some_and(|section| placements[fi][section.index()].out_sec == DROPPED);
                let discarded_alloc = !LLD && discarded_local && input_section.sh_flags & SHF_ALLOC != 0;
                if !LLD && discarded_local && !gnu_ignored_in(obj, shndx) {
                    bail!(
                        "{}: symbol `{}` referenced in section `{}` is defined in a discarded section",
                        obj.name,
                        String::from_utf8_lossy(obj.sym_name(sym)),
                        String::from_utf8_lossy(obj.section_name(input_section))
                    );
                }
                let mut mapped_addend = rela.r_addend;
                let mut target = 'target: {
                    if discarded_alloc {
                        None
                    } else if si == 0 {
                        Some((0, 0))
                    } else if si < obj.first_global {
                        if sym.sym_type() == STT_SECTION {
                            if obj.e_machine == bald_elf_types::EM_ARM
                                && rela.rtype() == bald_output_rel_symbols::R_ARM_TARGET2
                                && local_map[fi][si] != 0
                            {
                                break 'target Some((local_map[fi][si], 0));
                            }
                            // Redirect to the output section's symbol; the input
                            // section's position inside it moves into the addend.
                            let Some(teff) = obj.sym_real_section(si) else {
                                // A section symbol of SHN_ABS has no output
                                // section to name: write against symbol 0 with
                                // its value in the addend, as GNU ld does (Mold
                                // #1741). Checked here, off the per-relocation
                                // path.
                                if sym.is_abs() {
                                    break 'target Some((
                                        0,
                                        i64::try_from(sym.st_value)
                                            .map_err(|e| integer(e, "absolute section symbol value exceeds i64"))?,
                                    ));
                                }
                                bail!("{}: section symbol with reserved index", obj.name);
                            };
                            let tp = placements[fi].get(teff.index()).with_context(|| {
                                format!(
                                    "{}: section symbol references missing input section {}",
                                    obj.name,
                                    teff.index()
                                )
                            })?;
                            if tp.out_sec == DROPPED {
                                // Point at the copy that won the election — but
                                // only from a non-allocated section. `.eh_frame`
                                // is allocated and the surviving copy carries its
                                // own FDE, so redirecting there produces two FDEs
                                // for one function and the next link refuses the
                                // image outright ("overlapping FDEs"). Debug
                                // sections are the opposite: their reference is
                                // still in the output and still needs a target.
                                let holder_alloc = input_section.sh_flags & SHF_ALLOC != 0;
                                // Only elected COMDAT/linkonce copies have a survivor;
                                // ordinary discarded sections cannot borrow a same-name target.
                                let twin = obj.sections[teff.index()].sh_flags & SHF_GROUP != 0
                                    || obj.section_name(&obj.sections[teff.index()]).starts_with(b".gnu.linkonce.");
                                match (!holder_alloc && !LLD && twin)
                                    .then(|| survivors.find(files, placements, fi, teff))
                                    .flatten()
                                {
                                    Some((out_sec, offset)) => Some((
                                        section_symbols.get(out_sec)?,
                                        i64::try_from(add_u64(offset, sym.st_value, "COMDAT survivor value")?)
                                            .map_err(|e| integer(e, "COMDAT survivor offset exceeds i64"))?,
                                    )),
                                    None => None,
                                }
                            } else if tp.out_sec == MERGE_SEC {
                                let map = &bin.merge[tp.merge_map().index()];
                                let offset = sym
                                    .st_value
                                    .checked_add_signed(rela.r_addend)
                                    .context("merged section reference overflows")?;
                                mapped_addend = 0;
                                Some((section_symbols.get(map.outsec.get())?, i64::try_from(map.map_offset(offset)?)?))
                            } else if let Some(output_section) = tp.out_sec.output_section() {
                                Some((
                                    section_symbols.get(output_section.get())?,
                                    i64::try_from(add_u64(tp.offset, sym.st_value, "section-symbol value")?)
                                        .map_err(|e| integer(e, "section-symbol addend exceeds i64"))?,
                                ))
                            } else {
                                Some((0, 0))
                            }
                        } else {
                            let mapped = *local_map
                                .get(fi)
                                .and_then(|symbols| symbols.get(si))
                                .with_context(|| format!("{}: missing local symbol mapping {si}", obj.name))?;
                            // Zero: a local defined in a discarded COMDAT copy.
                            (mapped != 0).then_some((mapped, 0))
                        }
                    } else {
                        let gidx = resolution
                            .file_globals
                            .get(fi)
                            .and_then(|globals| globals.get(si - obj.first_global))
                            .with_context(|| format!("{}: missing global symbol mapping {si}", obj.name))?;
                        let mapped = *global_map
                            .get(gidx.index())
                            .with_context(|| format!("{}: unmapped global symbol {si}", obj.name))?;
                        let holder = obj.section_name(input_section);
                        if !LLD && mapped == 0 && !gnu_ignored_in(obj, shndx) {
                            discarded_global(files, bin, resolution, *gidx, (obj.name, holder))?;
                        }
                        (mapped != 0).then_some((mapped, 0))
                    }
                };
                // That an R_LARCH_ALIGN has a symbol says how to read its addend
                // (log2 of the alignment). Which symbol does not matter: keep
                // one, and the addend, if this one is dropped or a section.
                if MARKERS
                    && obj.e_machine == EM_LOONGARCH
                    && rela.rtype() == 102
                    && si != 0
                    && (target.is_none() || sym.sym_type() == STT_SECTION)
                {
                    mapped_addend = rela.r_addend;
                    target = Some((section_symbols.get(p.out_sec.output_index() as u32)?, 0));
                }
                let relaxed = deletions.remap(input_id, rela.r_offset.into()).get();
                let relaxed = legacy.as_ref().map_or(relaxed, |array| array.offset(relaxed));
                let r_offset = add_u64(p.offset, relaxed, "relocation output offset")?;
                let got2 = if bald_elf_ppc32::got2_relative(rela.rtype(), rela.r_addend) {
                    i64::try_from(got2).map_err(|e| integer(e, ".got2 offset exceeds i64"))?
                } else {
                    0
                };
                if target.is_none() && input_section.sh_flags & SHF_ALLOC == 0 {
                    let name = obj.section_name(input_section);
                    let value = u64::from(
                        matches!(name, b".debug_ranges" | b".zdebug_ranges")
                            || LLD && matches!(name, b".debug_loc" | b".zdebug_loc"),
                    );
                    tombstones.push((p.out_sec.output_index(), r_offset, rela.rtype(), value));
                }
                let input = rela;
                let rela = Rela { r_addend: mapped_addend, ..rela };
                let (source, rewritten_target) = if LLD && target.is_none() {
                    let section_symbol = sym.sym_type() == STT_SECTION;
                    (Rela { r_info: if section_symbol { 0 } else { u64::from(rela.rtype()) }, ..rela }, Some((0, 0)))
                } else {
                    (rela, target)
                };
                let relocation = bald_elf_partial_reuse::rewrite(source, r_offset, rewritten_target, got2, reuse)?;
                if marker && relocation.r_info != 0 {
                    // Its operand, not an offset into the section it names.
                    records.push(Rela { r_addend: input.r_addend, ..relocation });
                } else {
                    records.push(relocation);
                }
            }
            Ok(())
        },
    )?;
    let sym_xindex = needs_xindex.then(|| {
        sym_sec
            .iter()
            .map(|sec| match *sec {
                SecIdx::Real(index) if index >= SHN_LORESERVE as u32 => index,
                SecIdx::Real(_) | SecIdx::Reserved(_) => 0,
            })
            .collect()
    });
    let plan = RelPlan {
        n_groups,
        n_content,
        n_hidden: u32::try_from(n_content - n_headers).map_err(|e| integer(e, "hidden section count exceeds u32"))?,
        shndx_of,
        syms,
        strtab,
        first_global,
        groups,
        group_flags,
        out_relas: tables.records,
        sym_xindex,
        tombstones: tables.tombstones,
    };
    Ok((plan, entry_value))
}

/// GNU ld refuses references to a discarded global outside debug and unwind sections.
#[cold]
fn discarded_global(
    files: &[FileRef<'_>],
    bin: &Bin,
    resolution: &Resolution<'_>,
    global: GlobalId,
    (file, holder): (&str, &[u8]),
) -> Result<()> {
    let Definition::Section(r) = resolution.globals[global.index()].def else { return Ok(()) };
    let Some(section) = files[r.file.index()].sym_real_section(r.sym.index()) else { return Ok(()) };
    if bin.placements[r.file.index()].get(section.index()).is_some_and(|p| p.out_sec == DROPPED) {
        bail!(
            "{file}: symbol `{}` referenced in section `{}` is defined in a discarded section",
            String::from_utf8_lossy(resolution.globals[global.index()].name()),
            String::from_utf8_lossy(holder)
        );
    }
    Ok(())
}
