pub mod reserve;

use anyhow::Result;
use bald_elf_types::{PT_GNU_EH_FRAME, PT_INTERP, PT_LOAD, PT_TLS, SHF_ALLOC, SHF_TLS};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_script_types::{ScriptItem, ScriptSecPlan, SectionNames};
use bald_script_sections::{Command, Sections};
use rustc_hash::{FxHashMap, FxHashSet};

/// PT_ARM_EXIDX, and PT_X86_64_UNWIND, as a `PHDRS` type number.
const PT_UNWIND_TABLE: u32 = 0x7000_0001;
/// SHT_ARM_EXIDX, and SHT_X86_64_UNWIND: the section such a header maps.
const SHT_UNWIND_TABLE: u32 = 0x7000_0001;

/// The output sections each `PHDRS` declaration holds, by index, in
/// section order: those assigned to it (`:name`, or the previous section's
/// assignment). GNU strips empty members; LLD retains empty input sections.
pub fn phdr_members(sc: &Sections, outsecs: &[OutputSection], order: &[OutputSectionId]) -> Result<Vec<Vec<usize>>> {
    phdr_members_with_anchors(sc, outsecs, order, &[])
}

/// Orphan anchors retain dropped predecessor descriptions in the PHDR history.
pub fn phdr_members_with_anchors(
    sc: &Sections,
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
) -> Result<Vec<Vec<usize>>> {
    collect(sc, outsecs, order, anchors, true, |_, _| {})
}

/// Complete header membership and the separate LLD placement owner.
pub struct LoadMembership {
    pub members: Vec<Vec<usize>>,
    pub owners: Vec<Option<usize>>,
}

/// Complete memberships and the last named LOAD controlling each LLD section.
pub fn load_members_with_anchors(
    sc: &Sections,
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
) -> Result<LoadMembership> {
    load_members::<false>(sc, outsecs, order, anchors)
}

/// LLD places retained empty inputs at their LOAD's congruent file offset.
/// So does a LOAD of nothing else, which stays in the table (LLD #94668):
/// loaders check every LOAD's offset against its address.
pub fn file_members_with_anchors(
    sc: &Sections,
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
) -> Result<LoadMembership> {
    load_members::<true>(sc, outsecs, order, anchors)
}

fn load_members<const INCLUDE_EMPTY: bool>(
    sc: &Sections,
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
) -> Result<LoadMembership> {
    let mut owners = vec![None; outsecs.len()];
    let members = collect(sc, outsecs, order, anchors, INCLUDE_EMPTY, |section, assigned| {
        owners[section] = assigned
            .iter()
            .rev()
            .copied()
            .find(|&index| sc.phdrs()[index].p_type == PT_LOAD)
            .filter(|_| outsecs[section].flags & SHF_ALLOC != 0);
    })?;
    Ok(LoadMembership { members, owners })
}

fn collect(
    sc: &Sections,
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
    include_empty: bool,
    selected: impl FnMut(usize, &[usize]),
) -> Result<Vec<Vec<usize>>> {
    if sc.lld {
        collect_for::<true>(sc, outsecs, order, anchors, include_empty, selected)
    } else {
        collect_for::<false>(sc, outsecs, order, anchors, include_empty, selected)
    }
}

/// For each script command, the LOAD that its `:name`s, or the last ones
/// before it, place a section in.
pub fn load_bindings(sc: &Sections) -> Vec<Option<usize>> {
    let mut loads = FxHashMap::<&bald_script_name::Name, usize>::default();
    for (index, declaration) in sc.phdrs().iter().enumerate() {
        if declaration.p_type == PT_LOAD {
            loads.entry(&declaration.name).or_insert(index);
        }
    }
    let mut last = None;
    let bindings = sc.commands().iter().map(|command| {
        if let Command::Output(output) = command
            && !output.phdrs.is_empty()
        {
            last = output.phdrs.iter().rev().find_map(|name| loads.get(name).copied());
        }
        last
    });
    bindings.collect()
}

fn collect_for<const LLD: bool>(
    sc: &Sections,
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
    include_empty: bool,
    mut selected: impl FnMut(usize, &[usize]),
) -> Result<Vec<Vec<usize>>> {
    let decls = sc.phdrs();
    let mut members: Vec<Vec<usize>> = vec![Vec::new(); decls.len()];
    // Each name's first declaration, and the next one of the same name.
    let mut firsts = FxHashMap::<&bald_script_name::Name, usize>::default();
    let mut nexts = vec![None; decls.len()];
    for (index, declaration) in decls.iter().enumerate().rev() {
        nexts[index] = firsts.insert(&declaration.name, index);
    }
    let assigned = |names: &[bald_script_name::Name]| -> Result<Option<Vec<usize>>> {
        if names.is_empty() {
            return Ok(None);
        }
        let mut assigned = Vec::new();
        for name in names {
            let first = firsts.get(name).copied();
            if first.is_none() && name != "NONE" {
                return Err(bald_error::implementation::message(format!("linker script: no PHDRS segment `{name}`")));
            }
            if LLD {
                assigned.extend(first);
            } else {
                assigned.extend(std::iter::successors(first, |&index| nexts[index]));
            }
        }
        // Header membership is unique. In LLD, repeating a tag still makes it
        // the final placement owner.
        if assigned.len() > 1 {
            let mut seen = FxHashSet::default();
            if LLD {
                assigned.reverse();
            }
            assigned.retain(|&index| seen.insert(index));
            if LLD {
                assigned.reverse();
            }
        }
        Ok(Some(assigned))
    };
    let history = |command: &Command| {
        if LLD && matches!(command, Command::Discard(_)) { Ok(None) } else { assigned(command.phdrs()) }
    };
    let mut current = if LLD {
        decls.iter().position(|declaration| declaration.p_type == PT_LOAD).into_iter().collect()
    } else {
        initial_members(sc, outsecs, order, anchors)?
    };
    if sc.default_precedes && LLD {
        for (index, command) in sc.commands().iter().enumerate() {
            if !sc.dropped(index)
                && let Some(assigned) = history(command)?
            {
                for index in assigned {
                    if decls[index].p_type == PT_LOAD && !current.contains(&index) {
                        current.push(index);
                    }
                }
            }
        }
    }
    // The script commands read so far: a description that came out empty
    // has no output section, but its `:phdr` still carries over to the
    // sections after it, as in ld.
    let mut read = 0;
    for &i in order {
        let si = i.index();
        let output = &outsecs[si];
        // A NOLOAD section with no `:phdr` of its own joins no segment, as
        // in ld (`lang_record_phdrs`): a loader zeroing p_memsz would
        // clear what NOLOAD keeps (`.noinit`).
        let own = match output.script_index() {
            Some(command) => match sc.commands().get(command) {
                Some(Command::Output(os)) => Some(&**os),
                _ => None,
            },
            None => bald_layout_script_types::output_description(sc, output),
        };
        if output.flags & SHF_ALLOC == 0 && own.is_none_or(|os| os.phdrs.is_empty()) {
            continue;
        }
        let unassigned_noload = !LLD && own.is_some_and(|os| os.noload && os.phdrs.is_empty());
        match output.script_index() {
            Some(command) => {
                for c in read.min(command)..=command {
                    if let Some(command) = sc.commands().get(c)
                        && !sc.dropped(c)
                        && let Some(segments) = history(command)?
                    {
                        current = segments;
                    }
                }
                read = read.max(command + 1);
            }
            None => {
                if !LLD
                    && !sc.default_precedes
                    && let Some(anchor) = anchors.get(si).and_then(|&anchor| usize::try_from(anchor).ok())
                {
                    for command in read..=anchor.min(sc.commands().len().saturating_sub(1)) {
                        if let Some(description) = sc.commands().get(command)
                            && !sc.dropped(command)
                            && let Some(segments) = history(description)?
                        {
                            current = segments;
                        }
                    }
                    read = read.max(anchor + 1);
                }
                if let Some(os) = bald_layout_script_types::output_description(sc, output) {
                    current = assigned(&os.phdrs)?.unwrap_or(current);
                }
            }
        }
        // Empty inputs contribute LLD flags and file offsets, but cannot keep
        // a LOAD alive. GNU strips them and unused linker-generated tables.
        // LLD adds each kept description to its headers too: an empty
        // `.tdata` still starts the thread block and gives it its alignment.
        // LLD discards a description holding only input patterns once its
        // empty linker-made sections are gone (`isDiscardable`). `FILL` is no
        // command to it. A `PROVIDE` places no bytes, needed or not.
        let kept = output.inputs.any()
            || own.is_some_and(|os| {
                !LLD || os.body.iter().any(|item| match item {
                    bald_script_sections::SecCommand::Input(_) | bald_script_sections::SecCommand::Fill(_) => false,
                    bald_script_sections::SecCommand::Assign(assignment) => !assignment.provide,
                    bald_script_sections::SecCommand::Data(_) => true,
                })
            });
        if (output.size == 0 && !(include_empty && LLD && kept) || unassigned_noload)
            && (LLD || unassigned_noload || !gnu_empty_member(output, own))
        {
            continue;
        }
        selected(si, &current);
        for &d in &current {
            if output.flags & SHF_ALLOC == 0 && sc.phdrs()[d].p_type == PT_LOAD {
                continue;
            }
            // Orphan loader tables between .interp and the next explicit
            // section must not enlarge the interpreter pathname. With enough
            // exports this exceeds the kernel's pathname limit and an otherwise
            // runnable image fails execve. Explicit :interp assignments remain
            // the script's responsibility.
            if sc.phdrs()[d].p_type == PT_INTERP && own.is_none() && output.name.as_ref() != b".interp" {
                continue;
            }
            // PT_GNU_EH_FRAME locates the search table: an orphan after
            // `.eh_frame_hdr` that merely inherits the tag must not widen it
            // (LLD #47031).
            if sc.phdrs()[d].p_type == PT_GNU_EH_FRAME && own.is_none() && output.name.as_ref() != b".eh_frame_hdr" {
                continue;
            }
            // PT_TLS is the thread-block template: an orphan after `.tbss`
            // that merely inherits it would become initial TLS data.
            if sc.phdrs()[d].p_type == PT_TLS && output.flags & SHF_TLS == 0 && own.is_none() {
                continue;
            }
            // LLD keeps a script's PT_ARM_EXIDX (PT_X86_64_UNWIND has the same
            // value) to its unwind table: a following section that merely
            // inherits the tag, such as an orphan `.gnu.hash`, would otherwise
            // be read as index entries by the unwinder (gold PR 20462).
            if LLD
                && sc.phdrs()[d].p_type == PT_UNWIND_TABLE
                && output.sh_type != SHT_UNWIND_TABLE
                && own.is_none_or(|os| os.phdrs.is_empty())
            {
                continue;
            }
            members[d].push(si);
        }
    }
    note_orphans(sc, outsecs, order, &mut members);
    Ok(members)
}

/// GNU KEEP and a dot marker retain the empty section's LOAD anchor.
#[cold]
fn gnu_empty_member(output: &OutputSection, own: Option<&bald_script_sections::OutputSection>) -> bool {
    own.is_some_and(|description| {
        description.body.iter().any(|command| {
            command.assign().is_some_and(|assignment| assignment.is_dot_marker())
                || output.inputs.boundary() && command.input().is_some_and(|input| input.keep)
        })
    })
}

/// Seed only the initial untagged prefix. A normal first tagged output
/// needs no forward plan and retains the ordinary single membership walk.
#[cold]
#[inline(never)]
fn initial_members(
    sc: &Sections,
    outputs: &[OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
) -> Result<Vec<usize>> {
    let output = order.iter().find_map(|id| {
        let output = &outputs[*id];
        let own = bald_layout_script_types::output_description(sc, output);
        (output.flags & SHF_ALLOC != 0
            && (output.size != 0
                || output.inputs.any()
                || output.inputs.boundary()
                || output.backend_metadata.produced())
            && !own.is_some_and(|description| description.noload && description.phdrs.is_empty()))
        .then_some((id.index(), output, own))
    });
    let Some((index, output, own)) = output else {
        return Ok(Vec::new());
    };
    // The ordinary walk installs these tags before reaching its first member.
    // Avoid allocating and resolving the same tag list a second time here.
    if own.is_some_and(|description| !description.phdrs.is_empty()) {
        return Ok(Vec::new());
    }
    let bound = output.script_index().or_else(|| {
        (!sc.default_precedes).then(|| anchors.get(index)).flatten().and_then(|&anchor| usize::try_from(anchor).ok())
    });
    if bound.is_some_and(|bound| {
        sc.commands()
            .iter()
            .enumerate()
            .take(bound.saturating_add(1))
            .any(|(index, command)| !sc.dropped(index) && !command.phdrs().is_empty())
    }) {
        return Ok(Vec::new());
    }
    forward_members(sc, outputs, output, (!sc.default_precedes).then(|| anchors.get(index).copied()).flatten())
}

/// An untagged allocated prefix takes the tags of the first tagged output
/// after it, for every PHDR declaration. GNU ld before 2.46 carried the final
/// tag list of one declaration's walk into the next, which put an orphan
/// `.note.gnu.property` ahead of the text into the last-named LOAD, so a RW
/// segment overlapped the text and the program crashed (PR 33720).
#[cold]
fn forward_members(
    sc: &Sections,
    outputs: &[OutputSection],
    output: &OutputSection,
    anchor: Option<i64>,
) -> Result<Vec<usize>> {
    let start = output
        .script_index()
        .or_else(|| anchor.and_then(|index| index.checked_add(1)).and_then(|index| usize::try_from(index).ok()))
        .unwrap_or(0)
        .min(sc.commands().len());
    // Removed zero-sized inputs still have a BFD section and can seed the
    // prefix before the first emitted output. They contribute no members.
    let start = outputs
        .iter()
        .filter_map(|candidate| {
            let command = candidate.script_index()?;
            (command < start
                && candidate.flags & SHF_ALLOC != 0
                && (candidate.inputs.any() || candidate.backend_metadata.produced())
                && bald_layout_script_types::output_description(sc, candidate)
                    .is_none_or(|description| !description.noload || !description.phdrs.is_empty()))
            .then_some(command)
        })
        .min()
        .unwrap_or(start);
    let forward =
        sc.commands()[start..].iter().find_map(|command| (!command.phdrs().is_empty()).then_some(command.phdrs()));
    let mut members = Vec::new();
    for (index, declaration) in sc.phdrs().iter().enumerate() {
        // GNU never inherits an untagged section into PT_INTERP.
        if declaration.p_type != PT_INTERP {
            let Some(names) = forward else {
                return Err(bald_error::implementation::literal("no sections assigned to phdrs"));
            };
            if names.contains(&declaration.name) {
                members.push(index);
            }
        }
    }
    Ok(members)
}

/// GNU groups orphan notes with adjacent NOTE outputs without clearing the
/// inherited assignments of following ordinary sections.
fn note_orphans(sc: &Sections, outputs: &[OutputSection], order: &[OutputSectionId], members: &mut [Vec<usize>]) {
    use bald_elf_types::{PT_NOTE, SHT_NOTE};
    if sc.lld
        || !sc.phdrs().iter().any(|decl| decl.p_type == PT_NOTE)
        || !order
            .iter()
            .any(|&id| outputs[id].sh_type == SHT_NOTE && outputs[id].script_index().is_none() && outputs[id].size != 0)
    {
        return;
    }
    let allocated: Vec<usize> = order
        .iter()
        .map(|id| id.index())
        .filter(|&id| outputs[id].flags & SHF_ALLOC != 0 && outputs[id].size != 0)
        .collect();
    for (index, _declaration) in sc.phdrs().iter().enumerate().filter(|(_, declaration)| declaration.p_type == PT_NOTE)
    {
        let mut at = 0;
        while at < allocated.len() {
            if outputs[allocated[at]].sh_type != SHT_NOTE {
                at += 1;
                continue;
            }
            let start = at;
            while at < allocated.len() && outputs[allocated[at]].sh_type == SHT_NOTE {
                at += 1;
            }
            let group = &allocated[start..at];
            if !group.iter().any(|&id| outputs[id].script_index().is_none())
                || !group.iter().any(|id| members[index].contains(id))
            {
                continue;
            }
            for &id in group {
                if !members[index].contains(&id) {
                    members[index].push(id);
                }
            }
            members[index].sort_by_key(|&id| outputs[id].addr);
        }
    }
}

/// A loader maps an empty LOAD's whole page when its address is inside one,
/// over the contents, `.bss` and permissions of a neighbour there. Such a
/// LOAD goes to the next page boundary instead, where nothing is mapped.
/// One whose sections were all dropped has no address: it follows the LOADs
/// before it, since glibc refuses a library whose LOADs do not ascend.
pub fn move_empty_loads_off_shared_pages(headers: &mut [bald_elf_abi::Phdr], page: u64) {
    let mut end = 0;
    for index in 0..headers.len() {
        let header = &mut headers[index];
        if header.p_type == PT_LOAD && header.p_memsz != 0 {
            end = end.max(header.p_vaddr.saturating_add(header.p_memsz));
        }
        if header.p_type == PT_LOAD && header.p_memsz == 0 && header.p_filesz == 0 && header.p_vaddr == 0 {
            // The top page of either address space has no boundary after it.
            header.p_vaddr = end.checked_next_multiple_of(page).filter(|next| next >> 32 == end >> 32).unwrap_or(0);
            continue;
        }
        if header.p_type != PT_LOAD
            || header.p_memsz != 0
            || header.p_filesz != 0
            || header.p_vaddr.is_multiple_of(page)
        {
            continue;
        }
        let start = header.p_vaddr - header.p_vaddr % page;
        let shared = headers.iter().any(|other| {
            other.p_type == PT_LOAD
                && other.p_memsz != 0
                && other.p_vaddr < start.saturating_add(page)
                && start < other.p_vaddr.saturating_add(other.p_memsz)
        });
        // The top page of either address space has no boundary after it.
        let Some(next) = start.checked_add(page).filter(|next| next >> 32 == start >> 32) else { continue };
        if shared {
            let header = &mut headers[index];
            // Congruent to the address, but not past the end of the file:
            // llvm-objcopy and llvm-strip refuse such a header.
            header.p_offset = next % header.p_align.max(1);
            header.p_vaddr = next;
        }
    }
}

/// Which empty LOADs keep an image from loading: the kernel and glibc take the
/// first LOAD for the start of the image, and glibc wants ascending addresses.
/// An image whose other LOADs do not ascend is for no such loader.
#[cold]
pub fn trips_loaders(headers: &[bald_elf_abi::Phdr]) -> Vec<bool> {
    let filled = |header: &&bald_elf_abi::Phdr| header.p_type == PT_LOAD && header.p_memsz != 0;
    let ascending = headers.iter().filter(filled).is_sorted_by_key(|header| header.p_vaddr);
    let trips = |(index, header): (usize, &bald_elf_abi::Phdr)| {
        let (before, after) = headers.split_at(index);
        ascending
            && header.p_type == PT_LOAD
            && header.p_memsz == 0
            && after.iter().find(filled).is_some_and(|next| {
                before.iter().rfind(filled).is_none_or(|last| last.p_vaddr > header.p_vaddr)
                    || next.p_vaddr < header.p_vaddr
            })
    };
    headers.iter().enumerate().map(trips).collect()
}

/// A placed NOBITS section has no file range to retag as a note.
struct FileBacked<'a>(&'a mut u32);
impl<'a> FileBacked<'a> {
    fn from_type(ty: &'a mut u32) -> Option<Self> {
        (*ty != bald_elf_types::SHT_NOBITS).then_some(Self(ty))
    }
    fn mark_note(self) {
        *self.0 = bald_elf_types::SHT_NOTE;
    }
}

/// BFD gives every output named by a GNU script NOTE header SHT_NOTE.
/// File offsets are placed by now, so a NOBITS output (`.bss`, NOLOAD)
/// stays NOBITS: as SHT_NOTE its bytes would overlap what follows it.
pub fn apply_note_types(
    sc: &Sections,
    outputs: &mut [OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
) -> Result<()> {
    if sc.lld || !sc.phdrs().iter().any(|decl| decl.p_type == bald_elf_types::PT_NOTE) {
        return Ok(());
    }
    let members = phdr_members_with_anchors(sc, outputs, order, anchors)?;
    for (declaration, group) in sc.phdrs().iter().zip(members) {
        if declaration.p_type == bald_elf_types::PT_NOTE {
            for index in group {
                if let Some(section) = FileBacked::from_type(&mut outputs[index].sh_type) {
                    section.mark_note();
                }
            }
        }
    }
    Ok(())
}

/// BFD's checks of a script's segments that have sections: no headers in a
/// segment other than a LOAD or a PHDR (PR 17512), and `.dynamic` first in
/// a PT_DYNAMIC.
#[cold]
pub fn gnu_segment_checks(
    index: usize,
    (p_type, headers): (u32, bool),
    secs: &[usize],
    outsecs: &[OutputSection],
) -> anyhow::Result<()> {
    let Some(&first) = secs.first() else { return Ok(()) };
    if headers && p_type != PT_LOAD && p_type != bald_elf_types::PT_PHDR {
        return Err(bald_error::implementation::message(format!(
            "non-load segment {index} includes file header and/or program header"
        )));
    }
    if p_type == bald_elf_types::PT_DYNAMIC && secs.len() > 1 && &*outsecs[first].name != b".dynamic" {
        return Err(bald_error::implementation::literal(
            "the first section in the PT_DYNAMIC segment is not the .dynamic section",
        ));
    }
    Ok(())
}

/// An empty `.bss` gives a read-only segment no write permission. Memory up to
/// it, past the file's bytes, would have to be zeroed, which loaders cannot do
/// there: they refuse the image. The segment ends at its other members.
/// Under `moved`, the segment is loaded elsewhere than it runs (`AT>`). Padding
/// up to any empty section would then go over what is loaded next, which took
/// no notice of it.
/// Gives the members left and, if that dropped any, where their memory ends.
pub fn without_empty_tail<'a>(outsecs: &[OutputSection], all: &'a [usize], moved: bool) -> (&'a [usize], Option<u64>) {
    let mut sections = all;
    while let [rest @ .., last] = sections
        && outsecs[*last].size == 0
        && (moved || outsecs[*last].is_nobits())
    {
        sections = rest;
    }
    let end = (sections.len() != all.len()).then(|| {
        let loaded = sections.iter().map(|&index| &outsecs[index]).filter(|o| o.flags & SHF_TLS == 0 || !o.is_nobits());
        loaded.map(|o| o.addr + o.size).max().unwrap_or(0)
    });
    (sections, end)
}

/// The load address of an LLD-mode LOAD at `vaddr` that `.tbss` leads. Loading
/// nothing, `.tbss` has no say: the first section that holds something has.
pub fn base_after_tbss(outsecs: &[OutputSection], sections: impl Iterator<Item = usize>, vaddr: u64) -> Option<u64> {
    let tbss = |section: &OutputSection| section.flags & SHF_TLS != 0 && section.is_nobits();
    let mut sections = sections.map(|index| &outsecs[index]).filter(|section| section.size != 0).peekable();
    let led = sections.peek().is_some_and(|first| tbss(first));
    let first = sections.find(|section| !tbss(section)).filter(|_| led)?;
    Some(first.lma.get().wrapping_sub(first.addr.wrapping_sub(vaddr)))
}

/// Whether one distance separates address from load address in every section
/// that holds anything.
pub fn one_load_distance(outsecs: &[OutputSection], sections: &[usize]) -> bool {
    let mut distances = sections
        .iter()
        .map(|&index| &outsecs[index])
        .filter(|section| section.size != 0)
        .map(|section| section.lma.get().wrapping_sub(section.addr));
    distances.next().is_none_or(|first| distances.all(|distance| distance == first))
}

/// A generated or input interpreter must contain bytes, even when a script
/// has not assigned its provisional size yet. Empty input sections do not count.
pub fn interpreter_section(
    sections: &[OutputSection],
    names: &SectionNames,
    plans: &[ScriptSecPlan],
    generated: Option<OutputSectionId>,
) -> Option<OutputSectionId> {
    let id = generated.or_else(|| names.get(b".interp".as_slice()).copied())?;
    let output = &sections[id.index()];
    (output.flags & SHF_ALLOC != 0 && (output.size > 0 || plans.iter().any(|p| p.out_sec == id && has_input_bytes(p))))
        .then_some(id)
}

/// Input bytes whose provisional output size is not assigned yet.
fn has_input_bytes(plan: &ScriptSecPlan) -> bool {
    plan.items.iter().any(|item| {
        matches!(item, ScriptItem::Input { advance, .. } if *advance > 0)
            || matches!(item, ScriptItem::DynamicRelocations { size, .. } if *size > 0)
            || matches!(item, ScriptItem::Data { size, .. } if *size > 0)
    })
}
/// Where a LOAD whose first member is `first` has the bytes of `member`, by load address.
#[inline(always)]
pub fn member_offset(first: &OutputSection, member: &OutputSection) -> u64 {
    first.offset.get().wrapping_add(member.lma.get().wrapping_sub(first.lma.get()))
}
/// The file offset at which the LOAD of these `members` maps `section`, which is in no segment itself (`:NONE`) but
/// lies below bytes the LOAD goes on to.
#[cold]
pub fn inside_load(outputs: &[OutputSection], members: &[usize], section: usize) -> Option<u64> {
    let (first, section) = (&outputs[*members.first()?], &outputs[section]);
    let last = members.iter().map(|&m| &outputs[m]).rfind(|o| o.size != 0 && !o.is_nobits())?;
    (section.size != 0 && first.lma <= section.lma && section.lma < last.lma).then(|| member_offset(first, section))
}
