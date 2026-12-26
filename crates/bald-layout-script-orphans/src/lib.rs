//! Where GNU ld puts an allocated orphan (ldelf.c `ldelf_place_orphan`,
//! ldlang.c `lang_insert_orphan` and `lang_output_section_find_by_flags`):
//! after the script's section of the orphan's class by name, else after the
//! last section whose flags and type match, each later orphan of a class
//! after the previous one — and in the statement list just past the anchor's
//! symbol assignments but before an assignment to `.`, which belongs to the
//! next section.

mod overwrite;

use bald_elf_types::{
    Arch, PF_W, PF_X, SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_NOTE, SHT_NULL, SHT_REL, SHT_RELA,
};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_script_flags::list::{Entry, List, START};
use bald_script_claim::Claim;
use bald_script_sections::{Command, SecCommand, Sections};
use std::cell::LazyCell;

// The bfd section flags ld compares.
const CONTENTS: u32 = 1 << 0;
const ALLOC: u32 = 1 << 1;
const LOAD: u32 = 1 << 2;
const READONLY: u32 = 1 << 3;
const CODE: u32 = 1 << 4;
const TLS: u32 = 1 << 5;

fn flags_of(o: &OutputSection) -> u32 {
    let mut flags = 0;
    if o.flags & SHF_ALLOC != 0 {
        flags |= ALLOC;
        if !o.is_nobits() {
            flags |= CONTENTS | LOAD;
        }
    } else if !o.is_nobits() {
        flags |= CONTENTS;
    }
    if o.flags & SHF_WRITE == 0 {
        flags |= READONLY;
    }
    if o.flags & SHF_EXECINSTR != 0 {
        flags |= CODE;
    }
    if o.flags & SHF_TLS != 0 {
        flags |= TLS;
    }
    flags
}

/// The ELF type BFD gives a section of its own when it makes it. It knows
/// many only once it writes them, and takes PowerPC32's PLT for the old one.
fn made_type(arch: Arch, made: &OutputSection, written: u32) -> u32 {
    match made.name.as_ref() {
        _ if !made.backend_metadata.produced() => written,
        b".plt" if arch == Arch::Ppc32 => SHT_NOBITS,
        b".got.plt" | b".igot" | b".igot.plt" | b".iplt" | b".glink" | b".plt.sec" | b".eh_frame_hdr" | b".dynbss" => {
            SHT_NULL
        }
        _ => written,
    }
}

/// ld's placement classes, each with the section name it anchors on.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Text,
    Rodata,
    Tdata,
    Data,
    Bss,
    Rel,
    Interp,
}

const CLASSES: [Class; 7] =
    [Class::Text, Class::Rodata, Class::Tdata, Class::Data, Class::Bss, Class::Rel, Class::Interp];

impl Class {
    fn of(o: &OutputSection, flags: u32) -> Class {
        if flags & LOAD != 0 && o.sh_type == SHT_NOTE {
            Class::Interp
        } else if flags & (LOAD | CONTENTS | TLS) == 0 {
            Class::Bss
        } else if flags & TLS != 0 {
            Class::Tdata
        } else if flags & READONLY == 0 {
            Class::Data
        } else if flags & LOAD != 0 && matches!(o.sh_type, SHT_REL | SHT_RELA) {
            Class::Rel
        } else if flags & CODE == 0 {
            Class::Rodata
        } else {
            Class::Text
        }
    }

    /// The section ld anchors the class on, and the flags it gives that
    /// section's statement while nothing has been placed in it.
    fn anchor(self) -> Option<(&'static [u8], u32)> {
        let data = CONTENTS | ALLOC | LOAD;
        Some(match self {
            Class::Text => (b".text", data | READONLY | CODE),
            Class::Rodata => (b".rodata", data | READONLY),
            Class::Tdata => (b".tdata", data | TLS),
            Class::Data => (b".data", data),
            Class::Bss => (b".bss", ALLOC),
            Class::Interp => (b".interp", data | READONLY),
            Class::Rel => return None,
        })
    }
}

/// What ld knows about an output section statement while placing orphans:
/// its flags, its ELF type once it has an output section (`SHT_NULL` for
/// one only data commands made), and whether input sections went into it.
#[derive(Clone, Copy)]
struct Statement {
    flags: u32,
    sh_type: Option<u32>,
    inputs: bool,
}

/// Where each allocated orphan goes, as (the script command it follows, -1
/// for none; its position among the orphans after that command).
#[expect(clippy::too_many_arguments, reason = "orphan placement combines script, output and original-input views")]
pub fn positions(
    sc: &Sections,
    outsecs: &[OutputSection],
    fed: &[bool],
    command_sections: &[Option<OutputSectionId>],
    lld: Option<&bald_script_empty_policy::Retention>,
    input_types: &[(OutputSectionId, u32)],
    input_writable: &[OutputSectionId],
    arch: Arch,
) -> Vec<Option<(i64, u32)>> {
    if lld.is_some() || sc.commands().iter().any(|c| matches!(c, Command::Output(o) if o.overwrite_orphan)) {
        return overwrite::positions(sc, outsecs, fed, command_sections, lld, arch);
    }
    let commands = &sc.commands();
    let script_names = |name: &[u8]| sc.output_index(name).is_some();
    let mut orphans: Vec<_> = outsecs
        .iter()
        .enumerate()
        .filter(|(_, output)| {
            output.flags & SHF_ALLOC != 0
                && output.combined_host().is_none()
                && !output.script_index().is_some_and(|index| !sc.dropped(index))
                && !script_names(&output.name)
                && sc.claim_linker_made(&output.name).is_none()
        })
        .collect();
    if orphans.is_empty() {
        return vec![None; outsecs.len()];
    }
    // The side table retains the first contributing input's order, including
    // inputs rebuilt as backend sections after the ordinary output list.
    let mut input_order = vec![usize::MAX; outsecs.len()];
    let mut input_type = vec![None; outsecs.len()];
    for (rank, (id, kind)) in input_types.iter().enumerate() {
        input_order[id.index()] = rank;
        input_type[id.index()].get_or_insert(*kind);
    }
    orphans.sort_by_key(|(id, _)| input_order[*id]);
    // BFD creates .dynamic before its backend's GOT tables. Placeholder
    // sections must not reverse that order within the writable orphan class.
    if let (Some(dynamic), Some(got)) = (
        orphans.iter().position(|(_, o)| o.name.as_ref() == b".dynamic"),
        orphans.iter().position(|(_, o)| matches!(o.name.as_ref(), b".got" | b".got.plt")),
    ) && dynamic > got
    {
        orphans[got..=dynamic].rotate_right(1);
    }
    // Property-note hosts retain NOTE type even after leading script data.
    // Build-id hosts acquire their input type only after orphan placement.
    let produced: Vec<_> = outsecs.iter().filter(|input| input.backend_metadata.produced()).collect();
    let made = || produced.iter().copied().filter(|input| input.size != 0);
    let claimed = |input: &OutputSection| match sc.claim_linker_made(&input.name) {
        Some(bald_script_sections::Place::Into { rank, .. }) => commands.iter().position(|command| {
            matches!(command, Command::Output(output) if output.body.iter()
                .any(|item| matches!(item, SecCommand::Input(spec) if spec.rank == rank)))
        }),
        Some(bald_script_sections::Place::Discard) => None,
        None => sc.output_index(&input.name),
    };
    let metadata_types: Vec<_> = made()
        .filter(|input| input.name.as_ref() == b".note.gnu.property")
        .filter_map(|input| Some((input.script_index().or_else(|| claimed(input))?, input.backend_type())))
        .collect();
    // A description that only collects the linker's own sections (`.plt :
    // { *(.plt) }`) has their flags, though they join it after this. Its name
    // cannot tell: PowerPC's `.plt` is a table of data.
    let mut hosted: Vec<(usize, u32, u32)> = Vec::new();
    for input in made().filter(|input| {
        input.flags & SHF_ALLOC != 0 && input.script_index().is_none() && !input.name.starts_with(b".note")
    }) {
        let Some(command) = claimed(input) else { continue };
        let flags = flags_of(input);
        let sh_type = made_type(arch, input, input.backend_type());
        if let Some((_, all, _)) = hosted.iter_mut().find(|(host, ..)| *host == command) {
            *all = (*all | flags) & (!READONLY | *all & flags);
        } else {
            hosted.push((command, flags, sh_type));
        }
    }
    let input_flags = |index: OutputSectionId| {
        let flags = flags_of(&outsecs[index]);
        if input_writable.binary_search(&index).is_ok() { flags & !READONLY } else { flags }
    };
    let statement_of = |entry: Entry| -> Option<Statement> {
        let (command, name, body, noload) = match entry {
            Entry::Orphan(oi) => {
                let o = &outsecs[oi];
                return Some(Statement {
                    flags: flags_of(o),
                    sh_type: Some(input_type[oi.index()].unwrap_or_else(|| made_type(arch, o, o.sh_type))),
                    inputs: true,
                });
            }
            Entry::Command(ci) => match &commands[ci] {
                Command::Output(os) if !sc.dropped(ci) => (ci, os.name.as_bytes(), &os.body, os.noload),
                Command::Assign(_) | Command::Output(_) | Command::Discard(_) | Command::Assert(..) => return None,
            },
        };
        let empty = command_sections
            .get(command)
            .copied()
            .flatten()
            .is_none_or(|oi| !fed.get(oi.index()).copied().unwrap_or(false) && outsecs[oi].size == 0);
        if empty && matches!(name, b".rela.dyn" | b".rel.dyn") {
            return Some(Statement { flags: 0, sh_type: None, inputs: false });
        }
        if empty
            && (name == b".interp"
                || arch.is_x86_family() && matches!(name, b".got" | b".iplt" | b".got.plt" | b".igot.plt"))
        {
            // ld has made these GOT and PLT sections by then, and of them only
            // `.got` already with an ELF type.
            let (flags, sh_type) = match name {
                b".interp" => (READONLY, None),
                b".iplt" => (READONLY | CODE, Some(SHT_NULL)),
                b".got" => (0, Some(bald_elf_types::SHT_PROGBITS)),
                _ => (0, Some(SHT_NULL)),
            };
            return Some(Statement { flags: flags | ALLOC | LOAD | CONTENTS, sh_type, inputs: name != b".interp" });
        }
        let named = if name == b".sdata" {
            CONTENTS | ALLOC | LOAD | bald_layout_script_flags::placement::SMALL
        } else {
            CLASSES
                .iter()
                .filter_map(|class| class.anchor())
                .find(|(anchor, _)| *anchor == name)
                .map_or(0, |(_, flags)| flags)
        };
        // An assignment or FILL makes ld create a named section before it
        // places orphans, with no flags yet: no orphan follows it.
        let created = body.iter().any(|c| matches!(c, SecCommand::Assign(_) | SecCommand::Fill(_)));
        let unplaced = Statement { flags: if created { 0 } else { named }, sh_type: None, inputs: false };
        let Some(oi) = command_sections.get(command).copied().flatten() else {
            if let Some(made) = produced.iter().find(|o| o.name.as_ref() == name) {
                return Some(Statement { flags: flags_of(made), sh_type: Some(made.sh_type), inputs: true });
            }
            return Some(unplaced);
        };
        let o = &outsecs[oi];
        let unfed = !fed.get(oi.index()).copied().unwrap_or(false);
        let hosted = hosted.iter().find(|(host, ..)| unfed && *host == command);
        let flags = hosted.map_or_else(|| input_flags(oi), |&(_, flags, _)| flags);
        if let Some(sh_type) = metadata_types
            .iter()
            .find(|(index, _)| *index == command)
            .map(|(_, sh_type)| *sh_type)
            .or(input_type[oi.index()])
            .or_else(|| hosted.map(|&(.., sh_type)| sh_type))
            .or_else(|| o.script_input_type().map(|kind| if unfed { made_type(arch, o, kind) } else { kind }))
        {
            // BFD gives a `(NOLOAD)` output, whose flags differ from its
            // inputs', no ELF type yet: no typed search matches it.
            let sh_type = if noload { SHT_NULL } else { sh_type };
            return Some(Statement { flags, sh_type: Some(sh_type), inputs: true });
        }
        if named != 0
            && !fed.get(oi.index()).copied().unwrap_or(false)
            && !body.iter().any(|c| matches!(c, SecCommand::Data(_)))
            && !o.backend_metadata.produced()
        {
            return Some(unplaced);
        }
        // A body that only moves `.` (`.stack : { . += 0x40; }`) has no flags yet when ld
        // places orphans, even beside an input pattern nothing matched: no orphan follows it.
        if o.backend_metadata.produced()
            || fed.get(oi.index()).copied().unwrap_or(false)
            || (o.size != 0
                && !body.iter().any(|c| matches!(c, SecCommand::Data(_)))
                && body.iter().any(|c| matches!(c, SecCommand::Input(_)))
                && !body.iter().filter_map(SecCommand::assign).any(|a| a.is_dot()))
        {
            let sh_type = if noload { SHT_NULL } else { made_type(arch, o, o.sh_type) };
            return Some(Statement { flags: input_flags(oi), sh_type: Some(sh_type), inputs: true });
        }
        // Script data supplies storage, but no input ELF type yet.
        if body.iter().any(|c| matches!(c, SecCommand::Data(_))) {
            return Some(Statement { flags: input_flags(oi), sh_type: Some(0), inputs: false });
        }
        Some(unplaced)
    };

    let mut list = List::new(commands.len());
    let mut class_anchor: [Option<usize>; 7] = [None; 7];
    let mut class_last: [Option<usize>; 7] = [None; 7];
    for (index, class) in CLASSES.iter().enumerate() {
        if let Some((name, _)) = class.anchor() {
            class_anchor[index] = (commands.iter().enumerate())
                .position(|(ci, c)| matches!(c, Command::Output(os) if os.name.as_bytes() == name) && !sc.dropped(ci))
                .map(List::command);
        }
    }
    // Where the script's relocation outputs start, if it places those of the PLT.
    let relocations = LazyCell::new(|| {
        let plt = commands.iter().position(|command| {
            matches!(command, Command::Output(output) if matches!(output.name.as_bytes(), b".rela.plt" | b".rel.plt"))
        })?;
        let rel = |&ci: &usize| statement_of(Entry::Command(ci)).is_some_and(|s| s.inputs && is_rel(s.sh_type));
        Some(List::command((0..plt).find(rel).unwrap_or(plt)))
    });
    let mut note_group = false;
    let mut dynamic_last = None;
    for (oi, o) in orphans {
        let flags = flags_of(o);
        let class = Class::of(o, flags);
        // GNU notes share the first existing hold: .interp, .rodata, or .text.
        // Its insertion cursor also controls later ordinary orphans of that class.
        let named_hold = |class: usize, name: &[u8]| {
            class_anchor[class].is_some()
                || list.nodes().any(
                    |node| matches!(list.entry(node), Entry::Orphan(index) if outsecs[index].name.as_ref() == name),
                )
        };
        let class = if class == Class::Interp && !named_hold(6, b".interp") {
            if named_hold(1, b".rodata") { Class::Rodata } else { Class::Text }
        } else {
            class
        };
        let ci = CLASSES.iter().position(|c| *c == class).unwrap_or(0);
        let id = OutputSectionId::from_usize_unchecked(oi);
        // The unwind header alone looks for its place with its final type.
        let sh_type = if *o.name == *b".eh_frame_hdr" { o.sh_type } else { made_type(arch, o, o.sh_type) };
        let mut after = class_last[ci].or(class_anchor[ci]).or_else(|| {
            find_by_flags::<true>(&list, &statement_of, flags, sh_type)
                .or_else(|| find_by_flags::<false>(&list, &statement_of, flags, sh_type))
        });
        let dynamic_header = matches!(
            o.name.as_ref(),
            b".dynsym" | b".dynstr" | b".hash" | b".gnu.hash" | b".gnu.version" | b".gnu.version_d" | b".gnu.version_r"
        );
        if dynamic_header && class_anchor[6].is_some() {
            after = dynamic_last.or(class_anchor[6]);
        }
        if class == Class::Rel
            && class_anchor[6].is_some()
            && matches!(o.name.as_ref(), b".rela.dyn" | b".rel.dyn" | b".relr.dyn" | b".relr.auth.dyn")
        {
            after = class_last[0].or(class_anchor[0]).or(after);
        }
        if o.sh_type == SHT_NOTE && flags & LOAD != 0 {
            if o.name.as_ref() == b".note.gnu.build-id" && class_last[ci].is_none() {
                after = class_anchor[ci].or_else(|| find_by_flags::<true>(&list, &statement_of, flags, o.sh_type));
            }
            if let Some(anchor) = note_anchor(&list, &statement_of, outsecs, command_sections, o.align) {
                note_group = true;
                after = anchor;
            }
        }
        let mut at = insert_after(&list, commands, after, &statement_of);
        // Loader relocation orphans extend the general relocation run. PLT
        // records belong to DT_JMPREL, so they cannot split that run.
        if class == Class::Rel
            && o.size != 0
            && !matches!(o.name.as_ref(), b".rela.plt" | b".rel.plt" | b".rela.iplt" | b".rel.iplt")
            && let Some(first) = *relocations
        {
            // As GNU ld, the run starts before the script's first relocation
            // output, so DT_RELA's one range covers the split records.
            let previous = list.before(first).find(|&node| match list.entry(node) {
                Entry::Orphan(_) => true,
                Entry::Command(index) => matches!(&commands[index], Command::Output(_) | Command::Discard(_)),
            });
            at = list.earlier(at, insert_after(&list, commands, previous, &statement_of));
        }

        // The named rodata hold precedes notes already orphaned into its
        // class, independently of which input object supplied them first.
        if o.name.as_ref() == b".rodata" && !script_names(b".interp") {
            let is_note =
                |&node: &usize| matches!(list.entry(node), Entry::Orphan(index) if outsecs[index].sh_type == SHT_NOTE);
            let next = list.after(at).next();
            if let Some(note) = list.nodes().take_while(|&node| Some(node) != next).find(is_note) {
                at = list.before(note).next().unwrap_or(START);
            }
        }
        // GNU records this cursor only after placing a note among existing
        // notes. A later non-note skips every remaining note, even across a
        // script separator, if its insertion cursor points into that group.
        let is_note = |&node: &usize| {
            statement_of(list.entry(node)).is_some_and(|s| s.sh_type == Some(SHT_NOTE) && s.flags & LOAD != 0)
        };
        if note_group
            && o.name.as_ref() != b".rodata"
            && o.sh_type != SHT_NOTE
            && list.after(at).next().is_some_and(|node| is_note(&node))
            && let Some(last) = list.after(at).filter(is_note).last()
        {
            at = insert_after(&list, commands, Some(last), &statement_of);
        }
        let entry = list.insert(at, id);
        if dynamic_header {
            dynamic_last = Some(entry);
        }
        class_last[ci] = Some(entry);
    }

    let mut out = vec![None; outsecs.len()];
    let mut anchor: i64 = -1;
    let mut position = 0u32;
    for node in list.nodes() {
        match list.entry(node) {
            Entry::Command(ci) => {
                anchor = ci as i64;
                position = 0;
            }
            Entry::Orphan(oi) => {
                out[oi.index()] = Some((anchor, position));
                position += 1;
            }
        }
    }
    out
}

// GNU ld's lang_insert_orphan groups loaded notes by descending alignment.
fn note_anchor(
    list: &List,
    statement_of: &impl Fn(Entry) -> Option<Statement>,
    outsecs: &[OutputSection],
    command_sections: &[Option<OutputSectionId>],
    alignment: u64,
) -> Option<Option<usize>> {
    let mut first = None;
    let mut previous = None;
    let mut before_first = None;
    let mut after = None;
    for node in list.nodes() {
        let entry = list.entry(node);
        let Some(statement) = statement_of(entry).filter(|statement| statement.sh_type.is_some()) else {
            continue;
        };
        if statement.sh_type == Some(SHT_NOTE) && statement.flags & LOAD != 0 {
            if first.is_none() {
                first = Some(node);
                before_first = previous;
            }
            let section = match entry {
                Entry::Command(command) => command_sections.get(command).copied().flatten(),
                Entry::Orphan(section) => Some(section),
            };
            if section.is_some_and(|section| outsecs[section].align >= alignment) {
                after = Some(node);
            }
        } else if first.is_some() {
            break;
        }
        previous = Some(node);
    }
    first.map(|_| after.or(before_first))
}

/// ld's `lang_output_section_find_by_flags`: the last statement of the
/// list that an orphan with these flags may follow. `typed` compares ELF
/// types too, as ld does before retrying without.
fn find_by_flags<const TYPED: bool>(
    list: &List,
    statement_of: &dyn Fn(Entry) -> Option<Statement>,
    flags: u32,
    sh_type: u32,
) -> Option<usize> {
    bald_layout_script_flags::placement::find(
        &list.nodes().collect::<Vec<_>>(),
        &|node| statement_of(list.entry(node)).map(|statement| (statement.flags, statement.sh_type)),
        flags,
        sh_type,
        TYPED,
    )
}

/// ld's `insert_os_after`: the place just past `after` (the start of the
/// list for none) and the assignments behind it — but before an assignment to
/// `.`, which sets up the next section's address. With no anchor, the first
/// assignment to `.` (the image's start) stays in front.
fn insert_after(
    list: &List,
    commands: &[Command],
    after: Option<usize>,
    statement_of: &dyn Fn(Entry) -> Option<Statement>,
) -> usize {
    let mut ignore_first = after.is_none();
    let mut dot_assignment = None;
    let mut at = after.unwrap_or(START);
    for node in list.after(at) {
        let entry = list.entry(node);
        match entry {
            Entry::Command(ci) => match &commands[ci] {
                Command::Assign(a) => {
                    if a.is_dot() && dot_assignment.is_none() {
                        if !ignore_first {
                            dot_assignment = Some(at);
                        }
                        ignore_first = false;
                    }
                }
                Command::Assert(..) => {}
                Command::Output(_) | Command::Discard(_) => {
                    return next_section(at, dot_assignment, statement_of(entry));
                }
            },
            Entry::Orphan(_) => return next_section(at, dot_assignment, statement_of(entry)),
        }
        at = node;
    }
    at
}

/// In front of the next section — or of the assignment to `.` before it, unless that section holds non-allocated input.
fn next_section(at: usize, dot_assignment: Option<usize>, next: Option<Statement>) -> usize {
    match dot_assignment {
        Some(assign) if next.is_none_or(|s| !s.inputs || s.flags & ALLOC != 0) => assign,
        _ => at,
    }
}

/// A point in the interleaved script and physical-section walk.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum OrphanAnchor {
    Section(OutputSectionId),
    Command(usize),
}

/// Empty overwrite descriptions, with the physical section after which their
/// assignments execute. Nonempty descriptions use the ordinary section events.
pub fn empty_overwrite_positions(
    arch: Arch,
    sc: &Sections,
    outsecs: &[OutputSection],
    fed: &[bool],
) -> Vec<(usize, Option<OrphanAnchor>)> {
    let mut by_command = vec![None; sc.commands().len()];
    for (oi, output) in outsecs.iter().enumerate() {
        if let Some(ci) = output.script_index() {
            by_command[ci] = Some(OutputSectionId::from_usize_unchecked(oi));
        }
    }
    if !sc.commands().iter().enumerate().any(|(ci, command)| matches!(command, Command::Output(output) if output.overwrite_orphan && by_command[ci].is_none())) { return Vec::new(); }
    overwrite::empty_positions(arch, sc, outsecs, fed, &by_command)
}

fn is_rel(sh_type: Option<u32>) -> bool {
    matches!(sh_type, Some(SHT_RELA | SHT_REL))
}

/// GNU ld anchors an orphan on the CANONICAL section for
/// its class — the one actually named `.text`, `.rodata`,
/// `.data`, `.bss` — and only falls back to matching
/// permissions when the script names no such section.
/// The difference shows up whenever a script has several
/// sections of one class: the kernel's real-mode script
/// has `.text`, `.text32` and `.text64`, and its
/// `pa_ro_end` is taken after the last of them, so an
/// orphan placed there instead of after `.text` ends up
/// outside the window the kernel maps executable.
pub fn canonical_name(o: &OutputSection) -> Option<&'static [u8]> {
    let perm = o.perm();
    if o.flags & SHF_ALLOC == 0 {
        None
    } else if o.flags & SHF_TLS != 0 {
        Some(if o.is_nobits() { b".tbss" } else { b".tdata" })
    } else if perm.bits() & PF_X != 0 {
        Some(b".text")
    } else if perm.bits() & PF_W != 0 {
        Some(if o.is_nobits() { b".bss" } else { b".data" })
    } else {
        Some(b".rodata")
    }
}
