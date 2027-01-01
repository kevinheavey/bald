//! Place input sections one at a time: small links, partial ones, and the
//! options that the parallel binner leaves out.
#![forbid(unsafe_code)]

pub mod runs;

use anyhow::{Result, bail};
use bald_arithmetic::{Pow2Alignment, offsets::place};
use bald_elf_types::{
    SHF_ALLOC, SHF_EXCLUDE, SHF_EXECINSTR, SHF_LINK_ORDER, SHF_MERGE, SHF_TLS, SHT_GROUP, SHT_LLVM_ADDRSIG, SHT_NOBITS,
    SHT_PROGBITS,
};
use bald_input_policy::{is_linker_ir_section, warnings::Sections as WarningSections};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_classify::{dropped_final_metadata, memtag_membership, uses_default_init_priority};
use bald_layout_bin_names::{
    SectionDisposition, decompressed_debug_name, discarded_note, incremental_pad_eligible, incremental_slot,
    is_gnu_property_section, is_riscv_attributes_section, merge_class_name, named_by_default_script,
    orphan_output_name, scripted_orphan_name, section_disposition_in,
};
use bald_layout_bin_script::{Contrib, ContribRank, apply_script_order};
use bald_layout_bin_types::BinCore;
use bald_layout_bin_types::options::BinOptions;
use bald_layout_merge_types::{MergeMapId, OutputSection, OutputSectionId};
use bald_layout_placement::{DROPPED, Deletions, EH_FRAME_SEC, Placement};
use bald_layout_script_types::OutSecs;
use bald_layout_types::LinkWarning;
use bald_merge_eligibility::is_mergeable;
use bald_script_expr::Expr;
use bald_script_sections::{Command, OutputSection as Output, Sections};
use bald_version_wildcards::rules::Rules;
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::FxHashSet;
#[inline(always)]
pub fn bin<'link, const COMMON: bool>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    opts: BinOptions<'_>,
    deletions: &Deletions,
) -> Result<BinCore<'link>> {
    // Ordinary serial links have no routing branch in the section loop.
    if opts.fragment.is_some() {
        bin_impl::<COMMON, true>(par, storage, files, discarded, opts, deletions)
    } else {
        bin_impl::<COMMON, false>(par, storage, files, discarded, opts, deletions)
    }
}
/// Sections from which their classification pays for being spread.
const PARALLEL: usize = 1 << 14;

/// What one input section asks of the output, in input order.
enum Item<'o, 'link> {
    Warning(LinkWarning<'link>),
    Merge(usize),
    Property(usize),
    RiscvAttributes(usize),
    EhFrame(usize),
    Place(Place<'o, 'link>),
}

/// The arrays of functions that the loader calls.
const STARTUP_ARRAYS: [&[u8]; 3] = [b".preinit_array", b".init_array", b".fini_array"];

/// The startup arrays that `script` describes, but that what it does not put there may not fit: one that takes
/// thread-local data, is in an overlay, has an address as well as a region, or comes before something that does not
/// move when the array grows.
fn confined_arrays(script: &Sections) -> Vec<&'static [u8]> {
    let takes_tls = |command: &Command| {
        let mut patterns = command.input_specs().flat_map(|spec| spec.sections());
        patterns.any(|pattern| pattern.matches(b".tdata") || pattern.matches(b".tbss"))
    };
    let mut arrays = Vec::new();
    for (index, command) in script.commands().iter().enumerate() {
        if let Some(output) = command.output()
            && let Some(name) = STARTUP_ARRAYS.into_iter().find(|name| *name == output.name.as_bytes())
            && (output.at.is_some()
                || output.overlay.is_some()
                || output.addr.is_some() && output.region.is_some()
                || takes_tls(command)
                || holds_back(output, &script.commands()[index + 1..]))
        {
            arrays.push(name);
        }
    }
    arrays
}

/// Whether one of the commands `after` a startup array has a load address, or an address that stays as it is when the
/// array grows: a constant, or one computed from what is in front.
fn holds_back(array: &Output, after: &[Command]) -> bool {
    // The later sections, and the symbols that hold an address behind the array.
    let (mut sections, mut symbols) = (FxHashSet::default(), FxHashSet::default());
    for command in after {
        let moves = |expression: &Expr, symbols: &FxHashSet<&[u8]>| {
            expression.any(&|node| {
                if let Expr::Sym(name) = node {
                    symbols.contains(name.as_bytes())
                } else if let Expr::Addr(name) | Expr::LoadAddr(name) = node {
                    sections.contains(name.as_bytes())
                } else if let Expr::SizeOf(name) = node {
                    *name == array.name
                } else {
                    // These read the address so far too.
                    matches!(node, Expr::Dot | Expr::Align(None, _))
                        || matches!(node, Expr::DataSegmentAlign(..) | Expr::DataSegmentRelroEnd(..))
                }
            })
        };
        let held = match command {
            Command::Output(output) => {
                output.at.is_some() || output.addr.as_ref().is_some_and(|address| !moves(address, &symbols))
            }
            Command::Assign(assignment) => assignment.is_dot() && !moves(&assignment.expr, &symbols),
            Command::Assert(..) | Command::Discard(_) => false,
        };
        if held {
            return true;
        }
        for assignment in command.assignments().filter(|assignment| !assignment.is_dot()) {
            if moves(&assignment.expr, &symbols) {
                symbols.insert(assignment.name.as_bytes());
            } else {
                symbols.remove(assignment.name.as_bytes());
            }
        }
        if let Some(output) = command.output() {
            sections.insert(output.name.as_bytes());
        }
    }
    false
}

/// Receives a file's items in input order.
type Sink<'s, 'o, 'link> = dyn FnMut(Item<'o, 'link>) -> Result<()> + 's;

/// An input section to place in the output section it names.
struct Place<'o, 'link> {
    shndx: usize,
    in_name: &'link [u8],
    /// Maybe a script's.
    name: &'o [u8],
    rank: ContribRank,
    unique: bool,
    /// Placed after its file's other sections, beside the one it describes.
    deferred: bool,
    priority: bool,
    /// The bit of its group in GNU ld's `.text`, if any.
    text_group: u8,
    flags: u64,
    sh_type: u32,
    entsize: u64,
    geometry: (u64, Pow2Alignment),
}

fn bin_impl<'o, 'link: 'o, const COMMON: bool, const ROUTING: bool>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    opts: BinOptions<'o>,
    deletions: &Deletions,
) -> Result<BinCore<'link>> {
    let strip_debug = opts.debug;
    let execstack = opts.notes.execstack();
    let relocatable = opts.mode.relocatable();
    let execstack = if relocatable && !opts.mode.lld() {
        files.iter().filter_map(|obj| obj.section_features.stack_note()).any(|exec| exec).then_some(true).or(execstack)
    } else {
        execstack
    };
    let script = opts.script;
    let orphan_classes = script.map(|sc| bald_layout_script_flags::orphans::Classes::new(sc, files, discarded));
    let naming = opts.naming();
    let mut outsecs = OutSecs {
        append_descriptions: opts.script.is_some_and(|s| (s.default_precedes || s.insert().is_some()) && !s.lld),
        ..Default::default()
    };
    let mut mbind = bald_layout_mbind::Groups::default();
    let bindings = bald_layout_script_types::ScriptBindings::new(opts.script);
    let mut merge_inputs = Vec::new();
    let mut property_inputs = Vec::new();
    let mut riscv_attribute_inputs = Vec::new();
    let mut priority_inputs = Vec::new();
    let mut link_order_inputs = Vec::new();
    let mut partial_secs = bald_layout_partial_sections::Sections::default();
    let mut link_order_secs = rustc_hash::FxHashMap::default();
    let mut link_warnings = Vec::new();
    let mut contribs: Vec<Contrib<'link>> = Vec::new();
    let stack_exec = execstack.unwrap_or_else(|| {
        files.iter().any(|obj| {
            obj.sections.iter().any(|s| {
                s.sh_type == SHT_PROGBITS
                    && s.sh_flags & SHF_EXECINSTR != 0
                    && obj.section_name(s) == b".note.GNU-stack"
            })
        })
    });
    let mut placements = Vec::with_capacity(files.len());
    let mut eh_frame_inputs = Vec::new();
    let mut gnu_text_groups = if !opts.mode.lld() && bald_layout_bin_classify::gnu_text::assignment_layout(script) {
        bald_layout_bin_classify::gnu_text::DEFERRED
    } else {
        0
    };
    let unique_names = Rules::last(opts.unique);
    let confined = script.filter(|_| opts.orphan_policy.unique()).map(confined_arrays).unwrap_or_default();
    // The headers and names of the sections are cold, and nothing here depends
    // on the sections before: large links read them in parallel.
    let classify = |file_idx: usize, sink: &mut Sink<'_, 'o, 'link>| -> Result<()> {
        let obj = files[file_idx];
        let mut claims = bald_layout_input_placement::claims(script, obj);
        let warnings = WarningSections::for_input(obj.name_flags.gnu_warnings(), opts.mode.lld());
        let comdat_mask = discarded[file_idx].as_deref();
        let mut group_member = vec![false; obj.sections.len()];
        if opts.mode.preserves_groups() {
            for (gsec, _) in obj.sections.iter().enumerate().filter(|(_, shdr)| shdr.sh_type == SHT_GROUP) {
                let content = obj.group_content(storage, gsec)?;
                let survives = !content.members.iter().any(|&m| comdat_mask.is_some_and(|msk| msk[m.index()]));
                if survives {
                    for &m in content.members {
                        group_member[m.index()] = true;
                    }
                }
            }
        }
        let deferred = |&i: &usize| relocatable && obj.sections[i].sh_flags & SHF_LINK_ORDER != 0;
        let count = obj.sections.len();
        for shndx in (0..count).filter(|i| !deferred(i)).chain((0..count).filter(deferred)) {
            let shdr = &obj.sections[shndx];
            let comdat_dropped = comdat_mask.is_some_and(|m| m[shndx]);
            // GNU ld and LLD copy a partial link's address-significance tables
            // unchanged; the writer clears their now stale symbol-table link.
            if !(obj.sec_class[shndx].named() || relocatable && shdr.sh_type == SHT_LLVM_ADDRSIG)
                || comdat_dropped
                || relocatable && opts.mode.lld() && shdr.sh_type == 0x6fff_4c0c
                || relocatable && memtag_membership(obj, shndx)
                || !relocatable && dropped_final_metadata(obj, shndx, opts.mode.lld())?
            {
                continue;
            }
            if bald_elf_section_contracts::discard_build_id(obj, shndx, relocatable && !opts.mode.lld()) {
                continue;
            }
            let raw_name = obj.section_name(shdr);
            let in_name = decompressed_debug_name(storage, obj, shndx, raw_name).unwrap_or(raw_name);
            if naming.discarded(obj, in_name) {
                continue;
            }
            let disposition = section_disposition_in(shdr, in_name, strip_debug, warnings);
            match disposition {
                SectionDisposition::Placed => {}
                SectionDisposition::LinkWarning(symbol) => {
                    sink(Item::Warning(LinkWarning { symbol, text: obj.section_bytes(shndx)? }))?;
                    if !relocatable && !(opts.mode.shared() && shdr.sh_flags & SHF_EXCLUDE == 0) {
                        continue;
                    }
                }
                SectionDisposition::Dropped => {
                    if !bald_layout_bin_names::explicit_stack_note(script, obj, shndx, naming.lld)
                        && !(relocatable
                            && (is_linker_ir_section(in_name)
                                || shdr.sh_flags & SHF_EXCLUDE != 0
                                    && !(strip_debug == bald_layout_bin_names::DebugOutput::Strip
                                        && bald_layout_bin_names::gnu_debugging_section(in_name))
                                || in_name.starts_with(b".gnu.warning.")))
                    {
                        continue;
                    }
                }
            }
            let script_place = bald_layout_bin_classify::script_placement::<COMMON>(&mut claims, obj, shndx, in_name)?;
            if script_place == Some(bald_script_sections::Place::Discard) {
                // What a property note says of its object's code stays true.
                if is_gnu_property_section(in_name) {
                    sink(Item::Property(shndx))?;
                }
                continue;
            }
            let ordered = if ROUTING {
                script_place
                    .is_none()
                    .then(|| {
                        bald_layout_input_placement::ordering_fragment_name(opts.fragment, obj, in_name, shdr.sh_flags)
                    })
                    .flatten()
            } else {
                None
            };
            if (!relocatable || opts.mode.lld() && !group_member[shndx])
                && ordered.is_none()
                && naming.merge_sections
                && !(opts.mode.lld() && (opts.orphan_policy.unique() || unique_names.matches(in_name)))
                && (script_place, naming.replacing_script) == (None, false)
                && shdr.sh_flags & SHF_MERGE != 0
                && !bald_layout_bin_classify::inserted_host(naming.lld, script, in_name)
                && is_mergeable(shdr, obj.section_bytes(shndx)?, obj.relocation_count(shndx) != 0)
            {
                sink(Item::Merge(shndx))?;
                continue;
            }
            if is_gnu_property_section(in_name) {
                sink(Item::Property(shndx))?;
                continue;
            }
            if is_riscv_attributes_section(in_name, obj.e_machine) {
                sink(Item::RiscvAttributes(shndx))?;
                continue;
            }
            if !relocatable && obj.is_eh_frame(in_name) {
                sink(Item::EhFrame(shndx))?;
                continue;
            }
            let mut name = if let Some(name) = ordered {
                name
            } else if COMMON && obj.common_storage.is_some() && in_name == b"COMMON" {
                b".bss"
            } else if !relocatable {
                scripted_orphan_name(obj, in_name, shdr, naming)
            } else if !opts.relocatable_merge_sections {
                if !opts.mode.lld()
                    && (in_name == b".stub"
                        || in_name.starts_with(b".gnu_extab") && shdr.sh_flags & bald_elf_types::SHF_WRITE == 0)
                {
                    bald_layout_default_names::gnu_extra_output_name(in_name)
                } else {
                    in_name
                }
            } else if shdr.sh_flags & SHF_MERGE != 0 {
                merge_class_name(storage, in_name, shdr.sh_flags, shdr.sh_entsize, shdr.sh_addralign)
            } else {
                orphan_output_name(obj.name, in_name, false, opts.mode.lld())
            };
            let mut text_group = 0;
            if !relocatable && !opts.mode.lld() && script.is_none() && name == b".text" {
                let group = bald_layout_default_names::text_group(in_name);
                if group < 5 {
                    text_group = 1u8 << group;
                }
            }
            let mut rank = ContribRank::ORPHAN;
            if let Some(bald_script_sections::Place::Into { name: into, rank: r, .. }) =
                script_place.filter(|_| !group_member[shndx] || opts.mode.lld() && !opts.mode.gold_groups())
            {
                name = into;
                rank = ContribRank::named(r)?;
            }
            let mut priority = false;
            if (!relocatable || opts.relocatable_merge_sections) && uses_default_init_priority(script, script_place) {
                let init_name =
                    if !relocatable { name } else { orphan_output_name(obj.name, in_name, false, opts.mode.lld()) };
                priority = bald_layout_bin_names::is_init_priority_output(init_name, opts.mode.lld());
            }
            // The loader finds one array of each kind, and the unwinder one ARM index. LLD's --unique splits the arrays,
            // and its programs crash. Data that cannot join an array, or has no room there, stays apart all the same.
            let sole = || {
                let array = || shdr.sh_flags & (SHF_ALLOC | SHF_TLS) == SHF_ALLOC && !confined.contains(&name);
                opts.mode.lld() && !relocatable && (name == b".ARM.exidx" || STARTUP_ARRAYS.contains(&name) && array())
            };
            let orphan = || {
                if script.is_some_and(|script| script.owns_addresses()) {
                    script_place.is_none()
                } else {
                    script_place.is_none()
                        && (opts.mode.lld()
                            || !if relocatable {
                                bald_layout_bin_names::named_by_relocatable_script(in_name, obj.e_machine)
                            } else {
                                named_by_default_script(in_name)
                                    || bald_layout_default_names::emulation_named(in_name, obj.e_machine)
                            })
                }
            };
            let unique = (group_member[shndx] && rank.spec().is_none())
                || (opts.orphan_policy.unique() && !sole() && orphan())
                || unique_names.matches(in_name);
            if !opts.mode.lld() && unique_names.matches(in_name) {
                rank = ContribRank::ORPHAN;
            }
            let (sec_size, align) = obj.section_geometry(shndx);
            let sec_size = sec_size - deletions.total(InputSectionId::from_usize_unchecked(file_idx, shndx));
            let Some(align) = Pow2Alignment::new(align) else {
                bail!("{}: section alignment {} is not a power of two", obj.name, align);
            };
            let place = Place {
                shndx,
                in_name,
                name,
                rank,
                unique,
                deferred: deferred(&shndx),
                priority,
                text_group,
                flags: shdr.sh_flags,
                sh_type: shdr.sh_type,
                entsize: shdr.sh_entsize,
                geometry: (sec_size, align),
            };
            sink(Item::Place(place))?;
        }
        Ok(())
    };
    let sections: usize = files.iter().map(|file| file.sections.len()).sum();
    let classified = (sections >= PARALLEL && rayon::current_num_threads() > 1).then(|| {
        let classified: Vec<_> = (par.into_iter(0..files.len()).with_max_len(4))
            .map(|file_idx| {
                let (mut items, mut unique) = (Vec::with_capacity(files[file_idx].sections.len() / 2), 0);
                let result = classify(file_idx, &mut |item| {
                    unique += usize::from(matches!(&item, Item::Place(place) if place.unique || place.deferred));
                    items.push(item);
                    Ok(())
                });
                (items, unique, result)
            })
            .collect();
        // Moving a growing table of 370,000 group members took 20 ms.
        outsecs.secs.reserve(classified.iter().map(|(_, unique, _)| unique).sum());
        classified
    });
    let mut assign = |file_idx: usize, file_placements: &mut [Placement], item: Item<'o, 'link>| -> Result<()> {
        let obj = files[file_idx];
        let input = |shndx| InputSectionId::from_usize_unchecked(file_idx, shndx);
        let place = match item {
            Item::Warning(warning) => {
                link_warnings.push(warning);
                return Ok(());
            }
            Item::Merge(shndx) => {
                file_placements[shndx] = Placement::merge(MergeMapId::from_usize_unchecked(merge_inputs.len()));
                merge_inputs.push(input(shndx));
                return Ok(());
            }
            Item::Property(shndx) => {
                property_inputs.push(input(shndx));
                return Ok(());
            }
            Item::RiscvAttributes(shndx) => {
                riscv_attribute_inputs.push(input(shndx));
                return Ok(());
            }
            Item::EhFrame(shndx) => {
                file_placements[shndx] = Placement { out_sec: EH_FRAME_SEC, offset: 0 };
                eh_frame_inputs.push(input(shndx));
                return Ok(());
            }
            Item::Place(place) => place,
        };
        let Place { shndx, in_name, name, rank, unique, flags, sh_type, entsize, .. } = place;
        let (sec_size, align) = place.geometry;
        gnu_text_groups |= place.text_group;
        if place.priority {
            priority_inputs.push(input(shndx));
        }
        if flags & SHF_LINK_ORDER != 0 {
            link_order_inputs.push(input(shndx));
        }
        let linked = (place.deferred && rank.spec().is_none())
            .then(|| file_placements.get(obj.sections[shndx].sh_link as usize)?.out_sec.output_section())
            .flatten();
        let idx = if !opts.mode.lld() && flags & bald_layout_mbind::FLAG != 0 {
            let command = rank.spec().and_then(|spec| bindings.command(spec, name));
            let id = mbind.section(&mut outsecs, name, &obj.sections[shndx], command, (unique, relocatable, linked))?;
            bald_layout_mbind::name_marker(&mut outsecs, in_name, id);
            id
        } else if unique {
            let unique_name = if opts.mode.lld() { name } else { in_name };
            let id = outsecs.add_unique(unique_name, flags, sh_type);
            bald_layout_mbind::name_marker(&mut outsecs, unique_name, id);
            id
        } else if let Some(target) = linked {
            *link_order_secs.entry((name, target)).or_insert_with(|| outsecs.add_another(name, flags, sh_type))
        } else {
            match rank.spec().and_then(|spec| bindings.command(spec, name)) {
                Some(command) => outsecs.get_script_sec(name, flags, sh_type, command),
                None if relocatable && !opts.mode.lld() => (orphan_classes.as_ref())
                    .and_then(|classes| classes.partial(&mut outsecs, name, flags, sh_type))
                    .unwrap_or_else(|| partial_secs.section(&mut outsecs, name, flags, sh_type)),
                None => match &orphan_classes {
                    Some(classes) => {
                        let (name, sh_type) =
                            bald_layout_bin_names::FoldedSection::classify(name, || in_name, sh_type, opts.mode.lld())
                                .parts();
                        classes.section(&mut outsecs, name, flags, sh_type, opts.mode.lld())
                    }
                    None if !opts.mode.lld() => outsecs.get_default_sec(name, flags, sh_type),
                    None => {
                        let (name, sh_type) =
                            bald_layout_bin_names::FoldedSection::classify(name, || in_name, sh_type, true).parts();
                        outsecs.get_sec_for(name, flags, sh_type, true)
                    }
                },
            }
        };
        let osec = &mut outsecs.secs[idx];
        let advance = if opts.incremental && incremental_pad_eligible(sh_type, flags, &osec.name) {
            incremental_slot(sec_size)
        } else {
            sec_size
        };
        let input = Stored { flags, sh_type, entsize, align, advance };
        let offset = match store(osec, input, obj.e_machine, relocatable, opts.mode.lld()) {
            Ok(offset) => offset,
            Err(Misfit::Threads) => return Err(bald_elf_section_contracts::tls_mismatch(&osec.name)),
            Err(Misfit::Size(error)) => return Err(anyhow::Error::msg(error)),
        };
        write_row(file_placements, shndx, idx, offset);
        if script.is_some() {
            contribs.push(Contrib {
                out_sec: idx,
                rank,
                name: in_name,
                section: InputSectionId::from_usize_unchecked(file_idx, shndx),
                align: align.get(),
                advance,
                sh_type,
                merge: flags & bald_elf_types::SHF_MERGE != 0,
            });
        }
        Ok(())
    };
    let mut run = |file_idx: usize, items: &mut dyn FnMut(&mut Sink<'_, 'o, 'link>) -> Result<()>| {
        let file_placements = storage
            .with_arena(|arena| arena.slice(files[file_idx].sections.len(), Placement { out_sec: DROPPED, offset: 0 }));
        items(&mut |item| assign(file_idx, file_placements, item))?;
        placements.push(file_placements);
        anyhow::Ok(())
    };
    match classified {
        None => (0..files.len()).try_for_each(|file_idx| run(file_idx, &mut |sink| classify(file_idx, sink)))?,
        Some(classified) => {
            for (file_idx, (items, _, result)) in classified.into_iter().enumerate() {
                let (mut items, mut result) = (Some(items), Some(result));
                run(file_idx, &mut |sink| {
                    items.take().into_iter().flatten().try_for_each(&mut *sink)?;
                    result.take().unwrap_or(Ok(()))
                })?;
            }
        }
    }
    let script_plans = match script {
        Some(sc) => apply_script_order(
            par,
            sc,
            &mut outsecs,
            vec![contribs],
            opts.page_size,
            files,
            &link_order_inputs,
            (
                (opts.mode.relocatable(), opts.mode.gold_groups()),
                opts.mode.lld(),
                opts.notes
                    .generated()
                    .with_properties(!property_inputs.is_empty() && !discarded_note(script, b".note.gnu.property"))
                    .with_attributes(files, &riscv_attribute_inputs),
            ),
        )?,
        None => Vec::new(),
    };
    Ok(BinCore {
        outsecs,
        placement_candidates: vec![None; placements.len()],
        placements,
        script_plans,
        merge_inputs,
        property_inputs,
        riscv_attribute_inputs,
        priority_inputs,
        link_order_inputs,
        stack_exec,
        link_warnings,
        eh_frame_inputs,
        gnu_text_groups,
        prescanned: None,
    })
}

/// What an output section takes from an input stored in it.
#[derive(Clone, Copy)]
pub struct Stored {
    pub flags: u64,
    pub sh_type: u32,
    pub entsize: u64,
    pub align: Pow2Alignment,
    /// The room that the input takes.
    pub advance: u64,
}

/// Why an input cannot go in its output section.
#[derive(Clone, Copy, Debug)]
pub enum Misfit {
    /// It mixes thread-local and other data.
    Threads,
    Size(&'static str),
}

/// Store an input at the end of its output section and return its offset.
#[inline(always)]
pub fn store(
    output: &mut OutputSection,
    input: Stored,
    machine: u16,
    relocatable: bool,
    lld: bool,
) -> Result<u64, Misfit> {
    if (output.flags ^ input.flags) & bald_elf_types::SHF_TLS != 0 && output.inputs.any() {
        return Err(Misfit::Threads);
    }
    bald_layout_bin_types::flags::add(output, input.flags, input.entsize, machine, relocatable, lld);
    append(output, input.sh_type, input.align, input.advance).map_err(Misfit::Size)
}

/// Note where the section `shndx` of a file went.
#[inline(always)]
pub fn write_row(rows: &mut [Placement], shndx: usize, section: OutputSectionId, offset: u64) {
    rows[shndx] = Placement { out_sec: section.into(), offset };
}

/// Put an input (or a packed chunk) at the end of its output section and
/// return its offset. The section keeps the strictest alignment, and any
/// stored input gives a zero-filled section contents in the file.
#[inline]
pub fn append(
    output: &mut OutputSection,
    sh_type: u32,
    align: Pow2Alignment,
    advance: u64,
) -> Result<u64, &'static str> {
    if output.sh_type == SHT_NOBITS && sh_type != SHT_NOBITS {
        output.sh_type = sh_type;
    }
    output.align = output.align.max(align.get());
    let (offset, end) = place(output.size, align, advance)?;
    output.size = end;
    Ok(offset)
}
