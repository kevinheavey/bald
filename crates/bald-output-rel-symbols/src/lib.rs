//! The symbols of a partial link's output: the inputs' locals in input order,
//! then the globals. Files and runs of globals are prepared in parallel and
//! joined in order.
#![forbid(clippy::pub_use)]
use anyhow::{Context, Result};
use bald_comdat_twins::placed::Survivors;
use bald_elf_abi::Sym;
use bald_elf_abi::labels::assembler_local;
use bald_elf_types::{
    EM_LOONGARCH, EM_RISCV, SHF_GROUP, SHN_ABS, SHN_UNDEF, SHT_GROUP, STB_GLOBAL, STB_WEAK, STT_FILE, STT_OBJECT,
    STT_SECTION,
};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, GlobalId, InputSectionId, SectionId};
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::{DROPPED, Deletions, MERGE_SEC, Placement};
use bald_layout_script_state::ScriptSymbols;
use bald_output_rel_metadata::symbol_bounds::{add_u64, push_name, symbol_index};
use bald_output_rel_metadata::{SymbolOptions, SymbolSection as SecIdx};
use bald_par::Par;
use bald_resolve_types::{Definition, Resolution};
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};

/// `st_info`, `st_other`, the section, `st_value` and `st_size`.
type Record = (u8, u8, SecIdx, u64, u64);

#[derive(Default)]
pub struct Symbols {
    pub syms: Vec<Sym>,
    /// Each symbol's section, which becomes its `st_shndx` at the end.
    pub secs: Vec<SecIdx>,
    pub strtab: Vec<u8>,
}

impl Symbols {
    /// The null symbol and the empty name.
    pub fn with_capacity(capacity: usize) -> Self {
        let (mut syms, mut secs) = (Vec::with_capacity(capacity), Vec::with_capacity(capacity));
        syms.push(bytemuck::Zeroable::zeroed());
        secs.push(SecIdx::Reserved(SHN_UNDEF));
        Self { syms, secs, strtab: vec![0] }
    }

    pub fn push_section(&mut self, shndx: u32) {
        self.secs.push(SecIdx::Real(shndx));
        // STB_LOCAL << 4 | STT_SECTION
        self.syms.push(Sym { st_info: STT_SECTION, ..bytemuck::Zeroable::zeroed() });
    }

    /// Append a symbol and return its index.
    fn push(&mut self, name: &[u8], (st_info, st_other, section, st_value, st_size): Record) -> Result<u32> {
        let index = symbol_index(self.syms.len())?;
        let st_name = push_name(&mut self.strtab, name)?;
        self.secs.push(section);
        self.syms.push(Sym { st_name, st_info, st_other, st_shndx: 0, st_value, st_size });
        Ok(index)
    }

    /// Append `parts` in order and return where the symbols of each begin.
    fn append(&mut self, par: &Par, mut parts: Vec<Self>) -> Result<Vec<u32>> {
        let mut starts = Vec::with_capacity(parts.len());
        let mut names = Vec::with_capacity(parts.len());
        let (mut start, mut name) = (self.syms.len(), self.strtab.len());
        for part in &parts {
            starts.push(symbol_index(start)?);
            start += part.syms.len();
            symbol_index(start)?;
            if let Some(last) = part.syms.last() {
                bald_output_rel_metadata::symbol_bounds::name_offset(name + last.st_name as usize)?;
            }
            names.push(name as u32);
            name += part.strtab.len();
        }
        par.iter_mut(&mut parts).zip(par.iter(&names)).for_each(|(part, name)| {
            part.syms.iter_mut().for_each(|symbol| {
                let at = symbol.st_name;
                symbol.st_name = at + name;
            })
        });
        let (mut syms, mut secs, mut strtab) = (
            vec![std::mem::take(&mut self.syms)],
            vec![std::mem::take(&mut self.secs)],
            vec![std::mem::take(&mut self.strtab)],
        );
        for part in parts {
            syms.push(part.syms);
            secs.push(part.secs);
            strtab.push(part.strtab);
        }
        self.syms = bald_parallel_write::par_flatten(par, syms);
        self.secs = bald_parallel_write::par_flatten(par, secs);
        self.strtab = bald_parallel_write::par_flatten(par, strtab);
        Ok(starts)
    }
}

/// A file's COMDAT groups in the output.
#[derive(Default)]
pub struct Groups {
    pub surviving: Vec<SectionId>,
    /// The other groups' signatures that name nothing else.
    pub dead_signatures: FxHashSet<usize>,
    /// The members of groups that a script dissolved. Their copies in other
    /// objects still give way to the first, so their symbols become weak.
    pub dissolved: FxHashSet<usize>,
}

/// Where a script puts a member of a group in one output section with anything
/// else (LLD mode's `.text : { *(.text .text.*) }`), a later link that has that
/// group already would discard the rest too. Such a group is dissolved.
pub fn groups<'link>(
    par: &Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    bin: &Bin<'link>,
    force_allocation: bool,
) -> Result<Vec<Groups>> {
    let placements = &bin.placements;
    let shared = if force_allocation { Vec::new() } else { shared_outputs(storage, files, bin)? };
    let scan = |(object, placements): (&FileRef<'link>, &&mut [Placement])| {
        let mut groups = Groups::default();
        for (section_index, header) in object.sections.iter().enumerate() {
            if header.sh_type != SHT_GROUP {
                continue;
            }
            let group_index =
                SectionId::try_from_usize(section_index).context("input COMDAT group section index exceeds u32")?;
            let content = object.group_content(storage, section_index)?;
            let mut outputs =
                content.members.iter().filter_map(|member| output_of(bin, placements.get(member.index())?));
            if force_allocation || !shared.is_empty() && outputs.any(|output| shared[output.index()]) {
                // A symbol that names more than the group stays.
                let signature = header.sh_info as usize;
                if (object.sym_real_section(signature))
                    .is_none_or(|section| object.sections[section.index()].sh_type == SHT_GROUP)
                {
                    groups.dead_signatures.insert(signature);
                }
                if !force_allocation {
                    groups.dissolved.extend(content.members.iter().map(|member| member.index()));
                }
                continue;
            }
            if (content.members.iter())
                .any(|&member| placements.get(member.index()).is_some_and(|placement| placement.out_sec != DROPPED))
            {
                groups.surviving.push(group_index);
            } else {
                groups.dead_signatures.insert(header.sh_info as usize);
            }
        }
        Ok(groups)
    };
    let found: Vec<Result<_>> = par.iter(files).zip(par.iter(placements)).with_max_len(8).map(scan).collect();
    found.into_iter().collect()
}

/// The output section that holds an input section, also if its strings merged.
fn output_of(bin: &Bin<'_>, placement: &Placement) -> Option<OutputSectionId> {
    match placement.out_sec {
        MERGE_SEC => Some(bin.merge[placement.merge_map().index()].outsec),
        section => section.output_section(),
    }
}

/// The output sections of a script's descriptions that hold more than the
/// members of one group. Empty if no description took a group's member.
fn shared_outputs<'link>(storage: &'link LinkStorage, files: &[FileRef<'link>], bin: &Bin<'link>) -> Result<Vec<bool>> {
    let outputs = &bin.outsecs.secs;
    if !outputs.iter().any(|output| output.flags & SHF_GROUP != 0 && output.script_index().is_some()) {
        return Ok(Vec::new());
    }
    let mut owners = vec![None; outputs.len()];
    let mut shared = vec![false; outputs.len()];
    for (file, (object, placements)) in files.iter().zip(&bin.placements).enumerate() {
        // The group each section is in, zero for none.
        let mut group_of = vec![0; object.sections.len()];
        for (group, header) in object.sections.iter().enumerate() {
            if header.sh_type == SHT_GROUP {
                for member in object.group_content(storage, group)?.members {
                    group_of[member.index()] = group;
                }
            }
        }
        for (placement, group) in placements.iter().zip(group_of) {
            let Some(output) = output_of(bin, placement).map(|output| output.index()) else { continue };
            let owner = (group != 0).then_some((file, group));
            shared[output] |= owner.is_none() || owners[output].is_some_and(|other| Some(other) != owner);
            owners[output] = owner;
        }
    }
    Ok(shared)
}

/// What both halves of the table read.
#[derive(Clone, Copy)]
pub struct Inputs<'a, 'link> {
    pub files: &'a [FileRef<'link>],
    pub resolution: &'a Resolution<'link>,
    pub bin: &'a Bin<'link>,
    pub options: SymbolOptions<'a>,
    pub deletions: &'a Deletions,
    /// Each output section's header index, zero for a hidden one.
    pub shndx_of: &'a [u32],
    /// Each file's.
    pub groups: &'a [Groups],
}

/// The only names to keep, if there is such a list.
type Wanted<'a> = Option<&'a FxHashSet<&'a [u8]>>;

/// Append the inputs' local symbols. Returns the output index of each file's
/// locals, zero for those left out.
pub fn locals<'link, const LLD: bool>(
    par: &Par,
    inputs: Inputs<'_, 'link>,
    wanted: Wanted<'_>,
    survivors: &Survivors<'link>,
    symbols: &mut Symbols,
) -> Result<Vec<Vec<u32>>> {
    let count = inputs.files.len();
    let parts: Vec<Result<_>> = if inputs.options.unique_locals {
        // The suffixes count each name's uses in the files before.
        let mut counts = FxHashMap::default();
        (0..count).map(|fi| file_locals::<LLD>(inputs, wanted, survivors, fi, Some(&mut counts))).collect()
    } else {
        (par.into_iter(0..count).with_max_len(8))
            .map(|fi| file_locals::<LLD>(inputs, wanted, survivors, fi, None))
            .collect()
    };
    let (parts, mut maps): (Vec<_>, Vec<_>) = parts.into_iter().collect::<Result<Vec<_>>>()?.into_iter().unzip();
    let starts = symbols.append(par, parts)?;
    par.iter_mut(&mut maps).zip(par.iter(&starts)).for_each(|(map, &start): (&mut Vec<u32>, _)| {
        map.iter_mut().filter(|index| **index != 0).for_each(|index| *index += start - 1);
    });
    Ok(maps)
}

pub const R_ARM_TARGET2: u32 = 41;

/// One file's locals. Its map holds their indices here, plus one.
fn file_locals<'link, const LLD: bool>(
    Inputs { files, bin, options, deletions, shndx_of, groups, .. }: Inputs<'_, 'link>,
    retained_names: Wanted<'_>,
    survivors: &Survivors<'link>,
    fi: usize,
    mut counts: Option<&mut FxHashMap<&'link [u8], u32>>,
) -> Result<(Symbols, Vec<u32>)> {
    let placements = &bin.placements;
    let (obj, Groups { surviving, dead_signatures, .. }) = (files[fi], &groups[fi]);
    let mut symbols = Symbols::default();
    let mut referenced = (options.discard_locals || options.discard_temps || options.retain.is_some())
        .then(|| bald_output_rel_metadata::referenced_locals(obj, placements[fi]))
        .transpose()?;
    if let Some(bits) = referenced.as_mut() {
        for group in surviving {
            let signature = obj.sections[group.index()].sh_info as usize;
            if signature < obj.first_global {
                bits[signature / 64] |= 1u64 << (signature % 64);
            }
        }
    }
    // The final link can read TARGET2 as GOT_PREL regardless of the -r
    // options. The contribution's offset belongs in the pointer stored in
    // the GOT, while the REL addend adjusts the address of the slot itself.
    let mut target2 = FxHashSet::default();
    if obj.e_machine == bald_elf_types::EM_ARM {
        for (section, holder) in placements[fi].iter().enumerate() {
            if holder.out_sec.output_section().is_some() {
                for rela in obj.relas_for(section)? {
                    if rela.rtype() == R_ARM_TARGET2 {
                        target2.insert(rela.sym() as usize);
                    }
                }
            }
        }
    }
    let mut file_name_needed = !LLD
        && !options.discard_locals
        && !obj.symbols.iter().take(obj.first_global).any(|sym| sym.sym_type() == STT_FILE);
    let mut map = vec![0u32; obj.first_global];
    // gold's `-r -X` names a group whose signature it dropped by the name of
    // the group section, through its section symbol. Bald names no group
    // section, so give the name to a symbol, as assemblers do.
    for group in surviving {
        let i = obj.sections[group.index()].sh_info as usize;
        let signature = obj.symbols.get(i).filter(|sym| i < obj.first_global && sym.sym_type() == STT_SECTION);
        if let Some(sym) = signature
            && map[i] == 0
            && let Some(section) = obj.sym_real_section(i).map(|section| &obj.sections[section.index()])
            && section.sh_type == SHT_GROUP
        {
            let name = Some(obj.sym_name(sym)).filter(|name| !name.is_empty());
            let name = name.unwrap_or_else(|| obj.section_name(section));
            map[i] = symbols.push(name, (0, 0, SecIdx::Reserved(SHN_ABS), 0, 0))? + 1;
        }
    }
    for (i, sym) in obj.symbols.iter().take(obj.first_global).enumerate() {
        let ty = sym.sym_type();
        if dead_signatures.contains(&i) {
            continue;
        }
        if sym.is_undef() || (ty == STT_SECTION && (!target2.contains(&i) || sym.is_abs() || map[i] != 0)) {
            continue;
        }
        if LLD && !options.keep_merge_temps && bald_output_rel_metadata::merge_temporary(obj, i) {
            if referenced.is_none() {
                referenced = Some(bald_output_rel_metadata::referenced_locals(obj, placements[fi])?);
            }
            if bald_output_rel_metadata::unreferenced(referenced.as_deref(), i) {
                continue;
            }
        }
        // Group-local signatures retain only their names.
        let in_group = obj
            .sym_real_section(i)
            .and_then(|section| obj.sections.get(section.index()))
            .is_some_and(|section| section.sh_type == SHT_GROUP);
        if !in_group
            && retained_names.is_some_and(|names| !names.contains(obj.sym_name(sym)))
            && bald_output_rel_metadata::unreferenced(referenced.as_deref(), i)
        {
            continue;
        }
        if !in_group
            && (options.discard_locals || (options.discard_temps && assembler_local(obj.sym_name_tail(sym), LLD)))
            && bald_output_rel_metadata::unreferenced(referenced.as_deref(), i)
        {
            continue;
        }
        let (shndx, value) = if sym.is_abs() || in_group {
            (SecIdx::Reserved(SHN_ABS), if in_group { 0 } else { sym.st_value })
        } else {
            let input_section = obj
                .sym_real_section(i)
                .with_context(|| format!("{}: local symbol {i} has no input section", obj.name))?;
            let p = placements[fi].get(input_section.index()).with_context(|| {
                format!("{}: local symbol {i} references missing input section {}", obj.name, input_section.index())
            })?;
            let (output_index, offset) = if p.out_sec == DROPPED {
                if LLD || !matches!(obj.e_machine, EM_RISCV | EM_LOONGARCH) {
                    continue;
                }
                // Only elected duplicates have a surviving twin. GC of
                // an ordinary section must not borrow a same-name target.
                let section = &obj.sections[input_section.index()];
                if section.sh_flags & SHF_GROUP == 0 && !obj.section_name(section).starts_with(b".gnu.linkonce.") {
                    continue;
                }
                let Some((section, offset)) = survivors.find(files, placements, fi, input_section) else {
                    continue;
                };
                (section as usize, offset)
            } else if p.out_sec == MERGE_SEC {
                let map = &bin.merge[p.merge_map().index()];
                (map.outsec.index(), map.map_offset(sym.st_value)?)
            } else {
                (p.out_sec.output_index(), p.offset)
            };
            (
                SecIdx::Real(
                    *shndx_of
                        .get(output_index)
                        .with_context(|| format!("{}: missing output section {output_index}", obj.name))?,
                ),
                add_u64(
                    offset,
                    if p.out_sec == MERGE_SEC {
                        0
                    } else {
                        let id = InputSectionId::from_usize_unchecked(fi, input_section.index());
                        deletions.remap(id, sym.st_value.into()).get()
                    },
                    "local symbol value",
                )?,
            )
        };
        if ty == STT_SECTION {
            // Only TARGET2 uses this local. Ordinary references to the same
            // input symbol still use the output section symbol and an addend.
            if !in_group {
                map[i] = symbols.push(b"", (bald_elf_types::STT_NOTYPE, 0, shndx, value, 0))? + 1;
            }
            continue;
        }
        if file_name_needed {
            let (path, member) = obj.source().encoded_parts();
            let name = member.unwrap_or(path);
            let name = name.rsplit('/').next().unwrap_or(name);
            symbols.push(name.as_bytes(), (STT_FILE, 0, SecIdx::Reserved(SHN_ABS), 0, 0))?;
            file_name_needed = false;
        }
        let name = obj.sym_name(sym);
        let numbered;
        let name = if let Some(counts) = counts.as_deref_mut()
            && ty != STT_FILE
        {
            let count = counts.entry(name).or_insert(0);
            numbered = [name, format!(".{count:x}").as_bytes()].concat();
            *count += 1;
            &numbered[..]
        } else {
            name
        };
        // Rebased with the table; the null symbol leaves zero free.
        map[i] = symbols.push(name, (sym.st_info, sym.st_other, shndx, value, sym.st_size))? + 1;
    }
    Ok((symbols, map))
}

pub struct Globals {
    /// Each global's output index, or zero.
    pub map: Vec<u32>,
    /// A script made some of the appended symbols local.
    pub script_locals: bool,
    /// The entry symbol's section, value and `st_info` when the retain list
    /// leaves the symbol out.
    pub filtered_entry: Option<(SecIdx, u64, u8)>,
}

#[derive(Default)]
struct GlobalPart {
    symbols: Symbols,
    indices: Vec<usize>,
    script_locals: bool,
    filtered_entry: Option<(SecIdx, u64, u8)>,
}

/// LLD's order of the globals, by the first object to name each; and
/// whether an object still refers to each unresolved one.
fn input_order(par: &Par, files: &[FileRef<'_>], resolution: &Resolution<'_>) -> (Vec<usize>, Vec<AtomicBool>) {
    let count = resolution.globals.len();
    let references: Vec<_> = (par.into_iter(0..count)).map(|_| AtomicBool::new(false)).collect();
    // Resolution IDs may have been assigned in parallel, so they are not an
    // output ordering. Find each one's first (file, symbol).
    let first: Vec<_> = (par.into_iter(0..count)).map(|_| AtomicU64::new(u64::MAX)).collect();
    let place = |fi: usize, local: usize| (fi as u64) << 32 | local as u64;
    (par.iter(files).enumerate().with_max_len(8)).for_each(|(fi, obj)| {
        for (local, symbol) in obj.symbols[obj.first_global..].iter().enumerate() {
            let index = resolution.file_globals[fi][local].index();
            let here = place(fi, local);
            if first[index].load(Relaxed) > here {
                first[index].fetch_min(here, Relaxed);
            }
            // Only unresolved globals consult these reference bits.
            // Defined inputs need no name decoding for this retention rule.
            let global = &resolution.globals[index];
            if (symbol.is_undef()
                || matches!(global.def, Definition::WeakUndef | Definition::DeferredUndef | Definition::Dynamic { .. })
                    && (global.name() != obj.sym_name(symbol)
                        || global.lost_copy != bald_resolve_types::LostCopy::None))
                && !references[index].load(Relaxed)
            {
                references[index].store(true, Relaxed);
            }
        }
    });
    let mut order: Vec<usize> = (par.iter(files).enumerate().with_max_len(8))
        .flat_map_iter(|(fi, obj)| {
            let first = &first;
            let globals = &resolution.file_globals[fi][..obj.symbols.len() - obj.first_global];
            (globals.iter().enumerate())
                .filter(move |(local, global)| first[global.index()].load(Relaxed) == place(fi, *local))
                .map(|(_, global)| global.index())
        })
        .collect();
    if order.len() != count {
        order.extend((0..count).filter(|&index| first[index].load(Relaxed) == u64::MAX));
    }
    (order, references)
}

/// Append the globals: LLD in input order, GNU ld by index. `retained` is
/// `bald_output_rel_policy::retained_globals`.
pub fn globals<const LLD: bool>(
    par: &Par,
    inputs: Inputs<'_, '_>,
    (script_symbols, entry): (Option<ScriptSymbols<'_>>, Option<GlobalId>),
    retained: &[bool],
    symbols: &mut Symbols,
) -> Result<Globals> {
    let Inputs { files, resolution, bin, options, deletions, shndx_of, groups } = inputs;
    let (placements, outsecs) = (&bin.placements, &bin.outsecs.secs);
    let tls_bytes = if bin.tls_common_sec.is_some() {
        bald_layout_common_storage::tls_bytes(&bin.common_offsets, resolution)
    } else {
        0
    };
    let common_offsets: FxHashMap<_, _> = bin.common_offsets.iter().copied().collect();
    let large_commons = bald_layout_common_storage::large::ids(files, resolution);
    let omitted = bald_output_rel_metadata::omitted_globals(par, files, resolution, bin)?;
    let needed = if LLD && options.gc_sections {
        bald_output_rel_metadata::needed_globals(files, resolution, bin, deletions)?
    } else {
        Vec::new()
    };
    // Command-line -u roots select members but do not strengthen weak ELF declarations.
    let mut input_bindings = Vec::new();
    if !LLD
        && resolution.globals.iter().any(|global| {
            global.strong_ref() == Some(bald_resolve_types::StrongReference::Forced)
                && matches!(
                    global.def,
                    Definition::WeakUndef
                        | Definition::DeferredUndef
                        | Definition::Dynamic { source: bald_resolve_types::DynamicSource::UNRESOLVED, .. }
                )
        })
    {
        input_bindings.resize(resolution.globals.len(), 0);
        for (fi, obj) in files.iter().enumerate() {
            for (si, symbol) in obj.symbols.iter().enumerate().skip(obj.first_global) {
                if symbol.is_undef() {
                    let binding = &mut input_bindings[resolution.file_globals[fi][si - obj.first_global].index()];
                    if symbol.binding() != STB_WEAK || *binding == 0 {
                        *binding = symbol.binding();
                    }
                }
            }
        }
    }
    let (input_order, object_references) =
        if LLD { input_order(par, files, resolution) } else { (Vec::new(), Vec::new()) };
    let emit = |index: usize, part: &mut GlobalPart| -> Result<()> {
        let g = &resolution.globals[index];
        let filtered = retained.get(index) == Some(&false);
        if !LLD
            && g.lost_copy == bald_resolve_types::LostCopy::Strong
            && !matches!(g.def, Definition::Section(_) | Definition::Absolute { .. })
            && g.strong_ref().is_none()
            || filtered && entry.is_none_or(|id| id.index() != index)
            || omitted[index]
                && !(g.lost_copy != bald_resolve_types::LostCopy::None
                    && (LLD || g.lost_copy == bald_resolve_types::LostCopy::Weak))
            || (LLD && !object_references[index].load(Relaxed) || needed.get(index) == Some(&false))
                && matches!(g.def, Definition::WeakUndef | Definition::DeferredUndef | Definition::Dynamic { .. })
        {
            return Ok(());
        }
        let unresolved_binding = || {
            input_bindings
                .get(index)
                .filter(|&&binding| {
                    binding != 0
                        && g.strong_ref() == Some(bald_resolve_types::StrongReference::Forced)
                        && g.lost_copy == bald_resolve_types::LostCopy::None
                })
                .copied()
                .unwrap_or_else(|| g.unresolved_binding())
        };
        let (st_info, st_other, shndx, value, size) = match g.def {
            Definition::DiscardedCommon { .. } => {
                return Ok(());
            }
            Definition::Section(r) => {
                let obj = files.get(r.file.index()).context("global definition references a missing input file")?;
                let sym = obj.symbols.get(r.sym.index()).with_context(|| {
                    format!("{}: global definition references missing symbol {}", obj.name, r.sym.index())
                })?;
                if sym.is_abs() {
                    (
                        g.defined_info(sym.st_info),
                        (sym.st_other & !0x3) | g.visibility(),
                        SecIdx::Reserved(SHN_ABS),
                        sym.st_value,
                        sym.st_size,
                    )
                } else {
                    let input_section = obj.sym_real_section(r.sym.index()).with_context(|| {
                        format!("{}: global symbol {} has no input section", obj.name, r.sym.index())
                    })?;
                    let p = placements
                        .get(r.file.index())
                        .and_then(|object_placements| object_placements.get(input_section.index()))
                        .with_context(|| {
                            format!(
                                "{}: global symbol {} references missing input section {}",
                                obj.name,
                                r.sym.index(),
                                input_section.index()
                            )
                        })?;
                    if p.out_sec == DROPPED {
                        // GC or `/DISCARD/` removes the definition, including its
                        // debug references (GNU ld PR 11542); a reference from
                        // anywhere else is refused below.
                        return Ok(());
                    } else {
                        let (output_index, mapped_value) = if p.out_sec == MERGE_SEC {
                            let map = &bin.merge[p.merge_map().index()];
                            (map.outsec.index(), map.map_offset(sym.st_value)?)
                        } else {
                            let id = InputSectionId::new(r.file, input_section);
                            let value = deletions.remap(id, sym.st_value.into());
                            (p.out_sec.output_index(), add_u64(p.offset, value.get(), "global symbol value")?)
                        };
                        let mut info = g.defined_info(sym.st_info);
                        if groups[r.file.index()].dissolved.contains(&input_section.index()) {
                            info = STB_WEAK << 4 | info & 0xf;
                        }
                        (
                            info,
                            (sym.st_other & !0x3) | g.visibility(),
                            SecIdx::Real(
                                *shndx_of
                                    .get(output_index)
                                    .with_context(|| format!("{}: missing output section {output_index}", obj.name))?,
                            ),
                            mapped_value,
                            sym.st_size,
                        )
                    }
                }
            }
            Definition::Common { .. } => bald_output_rel_metadata::common_symbol(
                g,
                bin,
                shndx_of,
                common_offsets.get(&GlobalId::from_usize_unchecked(index)).copied(),
                tls_bytes,
                options.common_type,
                large_commons.contains(&GlobalId::from_usize_unchecked(index)),
            )?,
            Definition::Absolute { value, size, sym_type, .. } => {
                ((STB_GLOBAL << 4) | sym_type, g.visibility(), SecIdx::Reserved(SHN_ABS), value, size)
            }
            Definition::WeakUndef => {
                ((unresolved_binding() << 4) | g.unresolved_type(), g.visibility(), SecIdx::Reserved(SHN_UNDEF), 0, 0)
            }
            Definition::Dynamic { source, weak, sym_type, .. } => {
                let bind = if source == bald_resolve_types::DynamicSource::UNRESOLVED
                    && g.strong_ref() == Some(bald_resolve_types::StrongReference::Forced)
                {
                    unresolved_binding()
                } else if g.lost_copy == bald_resolve_types::LostCopy::Unique {
                    bald_elf_types::STB_GNU_UNIQUE
                } else if weak {
                    STB_WEAK
                } else {
                    STB_GLOBAL
                };
                ((bind << 4) | sym_type, g.visibility(), SecIdx::Reserved(SHN_UNDEF), 0, 0)
            }
            // Script assignment: preserve typed phase offsets and frontend metadata.
            Definition::LinkerDefined
                if let Some(symbols) = script_symbols
                    && let Some(&value) = symbols.values.get(g.name()) =>
            {
                let (record, localized) = bald_output_rel_metadata::script::symbol(
                    bald_output_rel_metadata::script::Inputs {
                        files,
                        resolution,
                        outputs: outsecs,
                        indices: shndx_of,
                        symbols,
                        options,
                    },
                    GlobalId::from_usize_unchecked(index),
                    value,
                )?;
                part.script_locals |= localized;
                record
            }
            // A `--defsym` alias of a COMMON `-d` placed shares its slot.
            Definition::LinkerDefined
                if let Some(section) = bin.common_sec
                    && !resolution.linker_aliases.is_empty()
                    && let Some(offset) =
                        resolution.aliased_common(g.name()).and_then(|target| common_offsets.get(&target)) =>
            {
                let shndx = SecIdx::Real(shndx_of[section.index()]);
                let info = (STB_GLOBAL << 4) | STT_OBJECT;
                (info, g.visibility(), shndx, *offset, 0)
            }
            Definition::LinkerDefined
                if let Some(visibility) = options.constructor_bounds
                    && let Some(record) =
                        bald_output_rel_metadata::constructor_symbol(g, bin, shndx_of, visibility) =>
            {
                record
            }
            // Left for the final link to define: keep how it was referenced.
            Definition::LinkerDefined | Definition::DeferredUndef => {
                ((unresolved_binding() << 4) | g.unresolved_type(), g.visibility(), SecIdx::Reserved(SHN_UNDEF), 0, 0)
            }
        };
        if filtered {
            // The selected entry can be absent from the output symbol table.
            part.filtered_entry = Some((shndx, value, st_info));
            return Ok(());
        }
        // Preserve the alias's own binding and size through partial links.
        let (st_info, size) = if resolution.is_defsym_alias(GlobalId::from_usize_unchecked(index)) {
            ((STB_GLOBAL << 4) | (st_info & 0xf), 0)
        } else {
            (st_info, size)
        };
        let st_other = st_other | if g.variant_cc { 0x80 } else { 0 };
        part.symbols.push(g.name(), (st_info, st_other, shndx, value, size))?;
        part.indices.push(index);
        Ok(())
    };
    let run = |positions: std::ops::Range<usize>| {
        let mut part = GlobalPart::default();
        for position in positions {
            emit(if LLD { input_order[position] } else { position }, &mut part)?;
        }
        Ok(part)
    };
    const RUN: usize = 4096;
    let count = resolution.globals.len();
    let runs: Vec<Result<GlobalPart>> =
        (par.into_iter(0..count.div_ceil(RUN))).map(|at| run(at * RUN..count.min((at + 1) * RUN))).collect();
    let mut globals = Globals { map: vec![0; count], script_locals: false, filtered_entry: None };
    let (mut parts, mut indices) = (Vec::with_capacity(runs.len()), Vec::with_capacity(runs.len()));
    for part in runs {
        let part = part?;
        globals.script_locals |= part.script_locals;
        globals.filtered_entry = part.filtered_entry.or(globals.filtered_entry);
        parts.push(part.symbols);
        indices.push(part.indices);
    }
    let starts = symbols.append(par, parts)?;
    for (indices, start) in indices.into_iter().zip(starts) {
        for (index, symbol) in indices.into_iter().zip(start..) {
            globals.map[index] = symbol;
        }
    }
    Ok(globals)
}
