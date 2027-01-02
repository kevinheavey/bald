//! Several TOCs for a GNU ppc64 link whose `-mcmodel=small` code needs more
//! than the 64 KiB one reaches (`bald_ppc64_tocs`). The link is laid out
//! with one; [`plan`] looks at the result and, when 16-bit offsets cannot
//! reach, groups the files; the link is then laid out again with room for
//! the later TOCs' GOT slots ([`open`]), and [`resolve`] finds their
//! addresses.
#![forbid(unsafe_code)]

mod groups;

use anyhow::Result;
use bald_elf_ppc64::toc_switch::{ADDRESS_LIMIT, MAX_TOCS};
use bald_elf_ppc64::{
    R_PPC64_GOT_DTPREL16_DS, R_PPC64_GOT_TLSGD16, R_PPC64_GOT_TLSLD16, R_PPC64_GOT_TPREL16_DS, R_PPC64_GOT16,
    R_PPC64_GOT16_DS, R_PPC64_REL14, R_PPC64_REL14_BRNTAKEN, R_PPC64_REL14_BRTAKEN, R_PPC64_REL24, V1_DESCRIPTOR,
    rtype_name, toc_relative16,
};
use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR};
use bald_got_key::GotEntry;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId, InputSymbolId, SectionFold, SymbolId, SymbolValue};
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_types::Layout;
use bald_ppc64_calls::{Callee, Calls};
use bald_ppc64_tocs::{Group, Plan, Start, Tocs};
use bald_resolve_types::{Definition, Resolution};
use groups::User;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

/// Whether `layout` can need [`plan`]: an input has 16-bit TOC offsets, and
/// they do not reach over the output's TOC.
pub fn may_need(layout: &Layout<'_>) -> bool {
    if !layout.target.arch.is_ppc64() || layout.target.lld || !layout.synthetic.got.short_reach {
        return false;
    }
    let size = |section: Option<OutputSectionId>| section.map_or(0, |section| layout.sections.outsecs[section].size);
    let got = layout.synthetic.got_sec;
    size(got) + size(toc_output(layout).filter(|&toc| Some(toc) != got)) > 0xff00
}

/// The output section holding the files' `.toc` sections: one of that name,
/// or the one a script puts them in with the GOT.
fn toc_output(layout: &Layout<'_>) -> Option<OutputSectionId> {
    let (outsecs, got) = (&layout.sections.outsecs, layout.synthetic.got_sec);
    named(layout, b".toc").filter(|&toc| outsecs[toc].size != 0).or_else(|| {
        let own = &outsecs[got?];
        let end = own.addr + own.size;
        let host = |id: &OutputSectionId| {
            let section = &outsecs[*id];
            // `.tbss` takes no addresses: what follows it lies "in" it.
            Some(*id) != got
                && !section.is_nobits()
                && section.size > own.size
                && section.addr <= own.addr
                && end <= section.addr + section.size
        };
        layout.sections.order.iter().copied().find(host).or(got)
    })
}

fn named(layout: &Layout<'_>, name: &[u8]) -> Option<OutputSectionId> {
    (layout.sections.order.iter().copied()).find(|&id| layout.sections.outsecs[id].name.as_ref() == name)
}

/// Group the files of `layout`, laid out with one TOC, so that small-model
/// code reaches what it needs. `None` when it does already, or cannot.
pub fn plan<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: &Layout<'link>,
    calls: Calls<'_, 'link>,
    (folds, scripted): (&[SectionFold], bool),
) -> Result<Option<Plan>> {
    let (outsecs, got) = (&layout.sections.outsecs, &layout.synthetic.got);
    let Some(output) = toc_output(layout) else { return Ok(None) };
    let (section, got_addr) = (&outsecs[output], layout.synthetic.got_addr);
    let movable = outsecs.iter().all(|section| section.addr.saturating_add(section.size) < ADDRESS_LIMIT / 2)
        // An assigned TOC pointer is every file's.
        && (resolution.lookup_idx(b".TOC."))
            .is_none_or(|id| matches!(resolution.globals[id.index()].def, Definition::LinkerDefined))
        && !(layout.target.arch == Arch::Ppc64V1 && layout.target.ppc64_power10_stubs);
    if !movable {
        return Ok(None);
    }
    let found: Vec<Option<User>> = par
        .iter(files)
        .enumerate()
        .map(|(file, _)| user(files, resolution, layout, output, file))
        .collect::<Result<_>>()?;
    let mut users: Vec<User> = found.into_iter().flatten().collect();
    let end = layout.synthetic.ppc64_toc.wrapping_add(0x8000);
    let slot_end = |slot: u32| {
        let (entry, offset) = got.entries[slot as usize];
        got_addr + offset + entry.size(got.word)
    };
    let fits_first = |user: &User| {
        user.span.is_none_or(|(_, last)| section.addr + last <= end)
            && user.slots.iter().all(|&slot| slot_end(slot) <= end)
    };
    if users.iter().all(fits_first) {
        return Ok(None);
    }
    let (tocs, runs) = groups::split(&mut users, fits_first, |slot| got.entries[slot as usize].0.size(got.word));
    if runs.len() >= MAX_TOCS {
        return Ok(None);
    }
    let Some(groups) = runs.iter().map(|run| group(files, layout, output, scripted, run)).collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    // The copied slots are written as part of the GOT.
    let copyable = layout.synthetic.got_sec.map(|got| &outsecs[got]).is_some_and(|got| {
        section.offset.get().wrapping_sub(got.offset.get()) == section.addr.wrapping_sub(got.addr)
            && !section.is_nobits()
            && runs.iter().all(|run| run.start.is_none_or(|start| section.addr + start >= got.addr + got.size))
    });
    if !copyable && groups.iter().any(|group| group.bytes != 0) {
        return Ok(None);
    }
    let mut plan = Plan { files: vec![0; files.len()], groups, output: section.name.to_vec(), ..Plan::default() };
    // The other files take the TOC of the one before them.
    let mut small = users.iter().zip(&tocs).peekable();
    let mut current = 0;
    for (file, toc) in plan.files.iter_mut().enumerate() {
        if let Some((_, &own)) = small.next_if(|(user, _)| user.file == file) {
            current = own as u16;
        }
        *toc = current;
    }
    share_sections(&mut plan, files, layout, folds);
    plan.users = toc_users(par, files, layout, calls)?;
    // `bald_ppc64_tocs::folds` keeps nearly all of these apart: a file calls
    // its own functions without a `nop`, and an ELFv1 descriptor holds its
    // file's TOC pointer.
    let shared = folds.iter().any(|fold| {
        let own = usize::from(plan.files[fold.removed().file().index()]);
        own != plan.group(fold.representative()) && plan.users.contains(&fold.representative())
    });
    Ok((!shared).then_some(plan))
}

/// The pieces of `.init` and `.fini` run on into each other with one r2, and
/// a folded section is the one kept in its place.
fn share_sections(plan: &mut Plan, files: &[FileRef<'_>], layout: &Layout<'_>, folds: &[SectionFold]) {
    for name in [b".init", b".fini"] {
        let mut first = None;
        for (file, object) in files.iter().enumerate() {
            for (index, header) in object.sections.iter().enumerate() {
                if header.sh_flags & SHF_EXECINSTR == 0
                    || object.section_name(header) != name
                    || layout.sections.placements[file].target(index).output_section().is_none()
                {
                    continue;
                }
                let first = *first.get_or_insert(plan.files[file]);
                if first != plan.files[file] {
                    plan.sections.insert(InputSectionId::from_usize_unchecked(file, index), first);
                }
            }
        }
    }
    for fold in folds {
        let toc = plan.group(fold.representative()) as u16;
        plan.sections.insert(fold.removed(), toc);
    }
}

/// The later TOC `run` stands for. None when room for it cannot be made.
fn group(
    files: &[FileRef<'_>],
    layout: &Layout<'_>,
    output: OutputSectionId,
    scripted: bool,
    run: &groups::Run,
) -> Option<Group> {
    let got = &layout.synthetic.got;
    let entries: Vec<GotEntry> = run.slots.iter().map(|&slot| got.entries[slot as usize].0).collect();
    let bytes: u64 = entries.iter().map(|entry| entry.size(got.word)).sum();
    let Some(start) = run.start else {
        // A script's body would have to place the slots.
        return (!scripted).then_some(Group { start: Start::End, entries, bytes });
    };
    let (file, index) = layout.sections.placements.iter().enumerate().find_map(|(file, table)| {
        let index = table.iter().enumerate().position(|(index, place)| {
            place.out_sec.output_section() == Some(output)
                && place.offset == start
                && files[file].sections[index].sh_size != 0
        });
        index.map(|index| (file, index))
    })?;
    let align = files[file].sections[index].sh_addralign;
    // Slots before a section that need not be aligned get room to be.
    let slack = if align < 8 && bytes != 0 { 8 } else { 0 };
    Some(Group {
        start: Start::Input(InputSectionId::from_usize_unchecked(file, index)),
        entries,
        bytes: (bytes + slack).next_multiple_of(align.max(1)),
    })
}

/// What `file`'s 16-bit TOC offsets have to reach, if it has any.
fn user(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    layout: &Layout<'_>,
    output: OutputSectionId,
    file: usize,
) -> Result<Option<User>> {
    let (object, got) = (files[file], &layout.synthetic.got);
    let mut slots = Vec::new();
    let mut small = false;
    let mut span: Option<(u64, u64)> = None;
    for (index, place) in layout.sections.placements[file].iter().enumerate() {
        let Some(section) = place.out_sec.output_section() else { continue };
        let size = object.sections[index].sh_size;
        if section == output && size != 0 {
            let (first, last) = span.unwrap_or((u64::MAX, 0));
            span = Some((first.min(place.offset), last.max(place.offset + size)));
        }
        // A field in data counts: it is relative to its file's TOC pointer.
        if object.sections[index].sh_flags & SHF_ALLOC == 0 {
            continue;
        }
        for rela in object.relas_for(index)?.iter() {
            let rtype = rela.rtype();
            if !toc_relative16(rtype) && rtype != R_PPC64_GOT_DTPREL16_DS {
                continue;
            }
            small = true;
            let symbol = InputSymbolId::from_usize_unchecked(file, rela.sym() as usize);
            let Ok(target) = bald_reloc::got_target(object, resolution, symbol) else { continue };
            // An access the link rewrites has no slot.
            let slot = match rtype {
                R_PPC64_GOT16 | R_PPC64_GOT16_DS => got.address_offset(target, rela.r_addend).ok(),
                // General dynamic, or the initial-exec load it becomes.
                R_PPC64_GOT_TLSGD16 => (got.get(&GotEntry::TlsIndex(target)).copied())
                    .or_else(|| got.tpoff_offset(target, rela.r_addend).ok()),
                R_PPC64_GOT_TLSLD16 => got.get(&GotEntry::TlsLdIndex).copied(),
                R_PPC64_GOT_TPREL16_DS => got.tpoff_offset(target, rela.r_addend).ok(),
                R_PPC64_GOT_DTPREL16_DS => got.dtpoff_offset(target, rela.r_addend).ok(),
                _ => None,
            };
            let found = slot.and_then(|offset| got.entries.binary_search_by_key(&offset, |entry| entry.1).ok());
            slots.extend(found.map(|index| index as u32));
        }
    }
    slots.sort_unstable();
    slots.dedup();
    Ok(small.then_some(User { file, span, slots }))
}

/// Whether an instruction with this relocation adds to r2.
fn reads_r2(rtype: u32) -> bool {
    rtype_name(rtype).is_some_and(|name| {
        let tail = name.strip_prefix("R_PPC64_").unwrap_or(name);
        !tail.contains("PCREL") && ["TOC16", "GOT16", "GOT_", "PLT16"].iter().any(|kind| tail.starts_with(kind))
    })
}

/// The code sections that need r2 to hold their TOC pointer: those that read
/// it, or call through a stub, or call another such section.
fn toc_users<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    layout: &Layout<'link>,
    calls: Calls<'_, 'link>,
) -> Result<FxHashSet<InputSectionId>> {
    type Found = (Vec<InputSectionId>, Vec<(InputSectionId, InputSectionId)>);
    let calls = calls.with_files(files).with_tocs(None);
    let found: Vec<Found> = par
        .iter(files)
        .enumerate()
        .map(|(file, object)| {
            let (mut users, mut callers) = Found::default();
            for (index, place) in layout.sections.placements[file].iter().enumerate() {
                if place.out_sec.output_section().is_none() || object.sections[index].sh_flags & SHF_EXECINSTR == 0 {
                    continue;
                }
                let caller = InputSectionId::from_usize_unchecked(file, index);
                let (first, mut uses) = (callers.len(), false);
                for rela in object.relas_for(index)?.iter() {
                    uses |= reads_r2(rela.rtype());
                    if uses {
                        break;
                    }
                    let branch = matches!(
                        rela.rtype(),
                        R_PPC64_REL24 | R_PPC64_REL14 | R_PPC64_REL14_BRTAKEN | R_PPC64_REL14_BRNTAKEN
                    );
                    if !branch || rela.sym() as usize >= object.symbols.len() {
                        continue;
                    }
                    let symbol = SymbolId::from_u32(rela.sym());
                    match calls.callee(file, object, symbol, rela.r_addend)? {
                        Callee::Stub => uses = true,
                        Callee::Section(callee) if callee != caller => callers.push((callee, caller)),
                        Callee::Section(_) | Callee::Address => {}
                    }
                }
                if uses {
                    callers.truncate(first);
                    users.push(caller);
                }
            }
            Ok((users, callers))
        })
        .collect::<Result<_>>()?;
    let mut callers: FxHashMap<InputSectionId, Vec<InputSectionId>> = FxHashMap::default();
    let mut users = FxHashSet::default();
    let mut pending = Vec::new();
    for (own, calls) in found {
        pending.extend(own);
        for (callee, caller) in calls {
            callers.entry(callee).or_default().push(caller);
        }
    }
    while let Some(section) = pending.pop() {
        if users.insert(section) {
            pending.extend(callers.remove(&section).unwrap_or_default());
        }
    }
    Ok(users)
}

/// Make room in `bin` for the GOT slots of `plan`'s later TOCs.
pub fn open(plan: &Plan, bin: &mut Bin<'_>) {
    // Last first: an earlier gap must not move the place of a later one.
    for group in plan.groups.iter().rev().filter(|group| group.bytes != 0) {
        let Start::Input(input) = group.start else {
            if let Some(output) = bin.outsecs.secs.iter_mut().find(|section| *section.name == *plan.output) {
                output.size = output.size.next_multiple_of(8) + group.bytes;
            }
            continue;
        };
        let (file, index) = (input.file().index(), input.section().index());
        let place = bin.placements[file].at(index);
        let Some(output) = place.out_sec.output_section() else { continue };
        if !bin.insert_at_input(output, (file, index, 0), group.bytes) {
            bin.outsecs.secs[output].size += group.bytes;
        }
        for table in &mut bin.placements {
            for i in 0..table.len() {
                let other = table.at(i);
                if other.out_sec != place.out_sec {
                    continue;
                }
                if other.offset >= place.offset {
                    table.set_offset(i, other.offset + group.bytes);
                }
            }
        }
    }
}

/// Place `plan`'s TOCs in `layout`, whose binning went through [`open`]: the
/// slots they copy, and what `.TOC.` is to each file.
pub fn resolve<'link>(
    plan: &Arc<Plan>,
    storage: &'link LinkStorage,
    resolution: &Resolution<'link>,
    layout: &mut Layout<'link>,
) -> Result<()> {
    let outsecs = &layout.sections.outsecs;
    let mut starts = Vec::with_capacity(plan.groups.len());
    let mut pointers = vec![layout.synthetic.ppc64_toc];
    let mut owned = Vec::new();
    for group in &plan.groups {
        let (output, end) = match group.start {
            Start::Input(input) => {
                let place = layout.sections.placements[input.file().index()].at(input.section().index());
                (place.out_sec.output_section(), place.offset)
            }
            Start::End => {
                let output = named(layout, &plan.output);
                (output, output.map_or(0, |output| outsecs[output].size))
            }
        };
        let lost = || bald_error::internal("a ppc64 TOC lost its place");
        let output = output.ok_or_else(lost)?;
        let offset = end.checked_sub(group.bytes).ok_or_else(lost)?;
        let address = outsecs[output].addr;
        let start = address + offset;
        let start = if group.entries.is_empty() { start } else { start.next_multiple_of(8) };
        let offset = start - address;
        owned.push((output, offset, end));
        starts.push(start);
        pointers.push((start & !0xff) + 0x8000);
    }
    let mut slots = FxHashMap::default();
    for (index, group) in plan.groups.iter().enumerate() {
        let mut address = starts[index];
        for &entry in &group.entries {
            // An address slot's key names its addend in the GOT itself.
            let offset = match layout.synthetic.got.address_entry(entry) {
                Some((target, addend)) => layout.synthetic.got.address_offset(target, addend)?,
                None => layout.synthetic.got.offset_of(entry)?,
            };
            slots.insert((index + 1, offset), address);
            address += entry.size(layout.synthetic.got.word);
        }
    }
    layout.sections.linker_contents.extend(owned.into_iter().filter(|(_, from, to)| from != to));
    let got_addr = layout.synthetic.got_addr;
    Plan::place_slots(Arc::make_mut(&mut layout.synthetic.got), got_addr, &starts);
    if let Some(toc) = resolution.lookup_idx(b".TOC.") {
        for (file, &group) in plan.files.iter().enumerate().filter(|(_, group)| **group != 0) {
            let Some(global) = resolution.file_globals[file].iter().position(|&id| id == toc) else { continue };
            let values = layout.symbols.values[file];
            let copy = storage.with_arena(|arena| arena.copy_slice(values));
            copy[values.len() - resolution.file_globals[file].len() + global] =
                SymbolValue::resolved(pointers[usize::from(group)]);
            layout.symbols.values[file] = copy;
        }
    }
    let v1 = layout.target.arch == Arch::Ppc64V1;
    let size = if v1 { V1_DESCRIPTOR } else { 8 };
    let plt = layout.dynamic.info.as_ref().and_then(|info| info.layout.plt.entries()).map_or(0, |plt| {
        let reserved = if v1 { V1_DESCRIPTOR } else { layout.target.arch.got_plt_reserved() * 8 };
        layout.sections.outsecs[plt.got].addr + reserved
    });
    layout.synthetic.ppc64_tocs = Some(Box::new(Tocs {
        plan: plan.clone(),
        pointers,
        slots,
        plt: (plt, size),
        iplt: (layout.synthetic.igot_addr, size),
    }));
    Ok(())
}
