//! Where GNU ld 2.44 puts allocated note sections when no script replaces
//! its default one.
//!
//! Its default script (`elf.sc`) names two kinds of note:
//! `.note.gnu.build-id` first of all, before `.interp`, and a block
//! (`.note.ABI-tag`, `.note.package`, ...) at the end of the read-only data,
//! after `.eh_frame` and `.gcc_except_table`. Every other allocated note —
//! `.note.gnu.property` among them, since the script spells it
//! `.note.gnu-property` — is an orphan. `ldelf_place_orphan` sends an orphan
//! note after `.interp` (after `.rodata` for a shared library, whose script
//! has no `.interp`), and `lang_insert_orphan` then moves it into the first
//! run of notes already placed: after the last note there at least as
//! aligned as it, or before them all when none is. So with a build ID a
//! glibc program reads `.note.gnu.property` (8), `.note.gnu.build-id` (4)
//! up front and `.note.ABI-tag` in the read-only data; without one the
//! property note joins the ABI tag there.

use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHT_NOBITS, SHT_NOTE};
use bald_layout_merge_types::{OutputSection, OutputSectionId};

/// The script's read-only-data note block, in its order (`.note.GNU-stack`
/// is discarded before it is reached).
const SCRIPT_NOTES: [&[u8]; 7] = [
    b".note.build-id",
    b".note.gnu-property",
    b".note.ABI-tag",
    b".note.package",
    b".note.dlopen",
    b".note.netbsd.ident",
    b".note.openbsd.ident",
];

/// Rank of the hand-placed sections (`--section-start`), which stay put.
const HAND_PLACED: u16 = 99;

/// Where a run of notes goes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    /// Ahead of everything, where the script names the build ID.
    Front,
    /// After `.interp`: the default place for an orphan note.
    AfterInterp,
    /// After `.rodata`: a shared library's default place for one.
    AfterRodata,
    /// After `.eh_frame` and the rest of the read-only data.
    ReadOnlyEnd,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    BuildId,
    /// Index into [`SCRIPT_NOTES`].
    Script(usize),
    Property,
    Orphan,
}

#[derive(Clone, Copy, Debug)]
struct Note {
    id: OutputSectionId,
    align: u64,
    kind: Kind,
}

fn is_note(s: &OutputSection) -> bool {
    s.sh_type == SHT_NOTE
        && !bald_layout_section_init::default_statement(&s.name)
        && s.flags & SHF_ALLOC != 0
        && s.rank != HAND_PLACED
        && s.script_index().is_none()
}

fn kind(name: &[u8]) -> Kind {
    if name == b".note.gnu.build-id" {
        Kind::BuildId
    } else if name == b".note.gnu.property" {
        Kind::Property
    } else if let Some(i) = SCRIPT_NOTES.iter().position(|n| *n == name) {
        Kind::Script(i)
    } else {
        Kind::Orphan
    }
}

/// The output sections in `order`, with the allocated notes moved to where
/// GNU ld 2.44 puts them.
///
/// Orphans are taken in `order`'s order, except that `.note.gnu.property`
/// comes first: ld merges every input's property note into the first
/// one's, which glibc's start files carry. (GNU ld's `--rosegment -z
/// separate-code`, which keeps orphan notes away from the build ID, is not
/// modelled: bald's `--rosegment` means something else and is the default.)
///
/// `input_ranks` gives the number of each output section's first input. Only
/// orphan notes of shared libraries need it.
pub fn place(
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    shared: bool,
    input_ranks: impl FnOnce() -> Vec<usize>,
) -> Vec<OutputSectionId> {
    let (rest, notes) = split(outsecs, order);
    let (run, place, script) = plan(&notes, shared);
    let ranks = if place == Place::AfterRodata { input_ranks() } else { Vec::new() };
    let first = first_rank(&run, &ranks);
    let at = position(outsecs, &rest, place, first, &ranks);
    let end = if script.is_empty() { at } else { position(outsecs, &rest, Place::ReadOnlyEnd, 0, &ranks) };
    splice(&rest, (at, &run), (end, &script))
}

/// The sections that stay, then the notes to place.
fn split(outsecs: &[OutputSection], order: &[OutputSectionId]) -> (Vec<OutputSectionId>, Vec<Note>) {
    let (mut rest, mut notes) = (Vec::with_capacity(order.len()), Vec::new());
    for &id in order {
        let section = &outsecs[id.index()];
        if is_note(section) {
            notes.push(Note { id, align: section.align, kind: kind(&section.name) });
        } else {
            rest.push(id);
        }
    }
    (rest, notes)
}

/// The notes that the orphans join with the orphans, where they go, and the
/// script's other notes, which go to the end of the read-only data.
fn plan(notes: &[Note], shared: bool) -> (Vec<Note>, Place, Vec<Note>) {
    let (mut run, mut script) = (Vec::new(), Vec::new());
    for &note in notes {
        match note.kind {
            Kind::BuildId => run.push(note),
            Kind::Script(_) => insert(&mut script, note),
            Kind::Property | Kind::Orphan => {}
        }
    }
    let (mut run, place, script) = if !run.is_empty() {
        (run, Place::Front, script)
    } else if !script.is_empty() {
        (script, Place::ReadOnlyEnd, run)
    } else {
        (run, if shared { Place::AfterRodata } else { Place::AfterInterp }, script)
    };
    join(&mut run, notes, Kind::Property);
    join(&mut run, notes, Kind::Orphan);
    (run, place, script)
}

fn join(run: &mut Vec<Note>, notes: &[Note], kind: Kind) {
    for &note in notes {
        if note.kind == kind {
            insert(run, note);
        }
    }
}

/// Put a note of the script where the script has it, and an orphan after the
/// last note at least as aligned as it.
fn insert(run: &mut Vec<Note>, note: Note) {
    run.push(note);
    let mut at = run.len() - 1;
    while at > 0 && passes(note, run[at - 1]) {
        run.swap(at - 1, at);
        at -= 1;
    }
}

fn passes(note: Note, other: Note) -> bool {
    match (note.kind, other.kind) {
        (Kind::Script(a), Kind::Script(b)) => a < b,
        _ => other.align < note.align,
    }
}

/// The number of the first input among these notes.
fn first_rank(run: &[Note], ranks: &[usize]) -> usize {
    let mut first = usize::MAX;
    for note in run {
        first = first.min(rank(note.id, ranks));
    }
    first
}

fn rank(id: OutputSectionId, ranks: &[usize]) -> usize {
    match ranks.get(id.index()) {
        Some(rank) => *rank,
        None => usize::MAX,
    }
}

/// The number of the first input of each of `count` output sections.
pub fn input_ranks(count: usize, inputs: impl Iterator<Item = OutputSectionId>) -> Vec<usize> {
    let mut ranks = vec![usize::MAX; count];
    for (rank, id) in inputs.enumerate() {
        ranks[id.index()] = ranks[id.index()].min(rank);
    }
    ranks
}

/// Where in `rest`, which has no notes, the notes for `place` go: after the
/// last section that they follow.
fn position(
    outsecs: &[OutputSection],
    rest: &[OutputSectionId],
    place: Place,
    first_note: usize,
    ranks: &[usize],
) -> usize {
    let mut rodata = false;
    for id in rest {
        rodata = rodata || is_rodata(&outsecs[id.index()]);
    }
    let mut at = 0;
    for i in 0..rest.len() {
        if follows(&outsecs[rest[i].index()], place, rodata, rank(rest[i], ranks) < first_note) {
            at = i + 1;
        }
    }
    at
}

fn is_rodata(s: &OutputSection) -> bool {
    s.flags & SHF_ALLOC != 0 && s.name.as_ref() == b".rodata"
}

/// Whether notes for `place` follow this section. `rodata` tells whether the
/// link has a `.rodata`, and `earlier` whether an input of this section comes
/// before those of the notes.
fn follows(s: &OutputSection, place: Place, rodata: bool, earlier: bool) -> bool {
    // Zero-filled orphans lie behind `.bss`, writable or not.
    let read_only = s.flags & SHF_ALLOC != 0 && s.flags & SHF_WRITE == 0 && s.sh_type != SHT_NOBITS;
    match place {
        Place::Front => false,
        Place::AfterInterp => s.flags & SHF_ALLOC != 0 && s.rank <= 3,
        Place::AfterRodata => {
            (if rodata { is_rodata(s) } else { read_only && s.rank < 27 })
                || earlier && read_only && s.rank == 27 && !bald_layout_section_init::default_statement(&s.name)
        }
        Place::ReadOnlyEnd => read_only && s.rank <= 29,
    }
}

/// `rest` with `run` before its section `at`, and `script` before `end`, which
/// is not before `at`.
fn splice(
    rest: &[OutputSectionId],
    (at, run): (usize, &[Note]),
    (end, script): (usize, &[Note]),
) -> Vec<OutputSectionId> {
    let mut out = Vec::with_capacity(rest.len() + run.len() + script.len());
    copy(&mut out, rest, 0, at);
    add(&mut out, run);
    copy(&mut out, rest, at, end);
    add(&mut out, script);
    copy(&mut out, rest, end, rest.len());
    out
}

#[expect(clippy::needless_range_loop, reason = "Aeneas has no model of a loop over a part of a slice")]
fn copy(out: &mut Vec<OutputSectionId>, rest: &[OutputSectionId], from: usize, to: usize) {
    for i in from..to {
        out.push(rest[i]);
    }
}

fn add(out: &mut Vec<OutputSectionId>, notes: &[Note]) {
    for note in notes {
        out.push(note.id);
    }
}

/// With an explicit text address, a lone property note ahead of the code
/// would anchor the header LOAD at the default base. GNU ld 2.47 names
/// .note.gnu.property in its read-only data block, so even a distant
/// .text can still reach __ehdr_start. Leave hand placement and other
/// sections that anchor the headers alone.
pub fn move_property_after_text(outsecs: &[OutputSection], order: &mut [OutputSectionId]) {
    if order.len() < 2 {
        return;
    }
    let (note, text) = (&outsecs[order[0].index()], &outsecs[order[1].index()]);
    if note.sh_type == SHT_NOTE
        && note.rank != HAND_PLACED
        && note.flags & (SHF_ALLOC | SHF_WRITE) == SHF_ALLOC
        && note.name.as_ref() == b".note.gnu.property"
        && text.name.as_ref() == b".text"
    {
        let end = position(outsecs, order, Place::ReadOnlyEnd, 0, &[]);
        for i in 1..end {
            order.swap(i - 1, i);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Kind, Note, Place, place, plan};
    use bald_layout_merge_types::OutputSectionId;

    fn note(id: usize, align: u64, kind: Kind) -> Note {
        Note { id: OutputSectionId::from_usize_unchecked(id), align, kind }
    }

    /// The first run and its place, and the script's other notes.
    fn planned(notes: &[Note], shared: bool) -> (Place, Vec<usize>, Vec<usize>) {
        let ids = |v: Vec<Note>| v.iter().map(|note| note.id.index()).collect();
        let (run, place, script) = plan(notes, shared);
        (place, ids(run), ids(script))
    }

    #[test]
    fn orphans_join_the_build_id_sorted_by_alignment() {
        // property(8), extra4, extra8, build ID(4), ABI tag(4)
        let notes = [
            note(1, 4, Kind::Orphan),
            note(0, 8, Kind::Property),
            note(2, 8, Kind::Orphan),
            note(3, 4, Kind::BuildId),
            note(4, 4, Kind::Script(2)),
        ];
        assert_eq!(planned(&notes, false), (Place::Front, vec![0, 2, 3, 1], vec![4]));
    }

    #[test]
    fn without_a_build_id_orphans_join_the_read_only_notes() {
        let notes = [
            note(0, 8, Kind::Orphan),
            note(1, 4, Kind::Orphan),
            note(5, 4, Kind::Script(3)),
            note(4, 4, Kind::Script(2)),
        ];
        assert_eq!(planned(&notes, false), (Place::ReadOnlyEnd, vec![0, 4, 5, 1], vec![]));
    }

    #[test]
    fn with_no_note_placed_the_first_orphan_takes_the_default_place() {
        let notes = [note(1, 4, Kind::Orphan), note(0, 8, Kind::Orphan)];
        assert_eq!(planned(&notes, true), (Place::AfterRodata, vec![0, 1], vec![]));
        assert_eq!(planned(&notes, false), (Place::AfterInterp, vec![0, 1], vec![]));
    }

    #[test]
    fn a_rodata_without_memory_holds_no_notes() {
        let section = |name: &[u8], flags, sh_type, rank| {
            let mut section = bald_layout_section_init::empty_section(name, flags, sh_type);
            section.rank = rank;
            section
        };
        let outsecs = [
            section(b".gnu.hash", 2, bald_elf_types::SHT_PROGBITS, 5),
            section(b".data", 3, bald_elf_types::SHT_PROGBITS, 60),
            section(b".rodata", 0, bald_elf_types::SHT_PROGBITS, 90),
            section(b".note.mine", 2, bald_elf_types::SHT_NOTE, 5),
        ];
        let id = OutputSectionId::from_usize_unchecked;
        let order = place(&outsecs, &[id(3), id(0), id(1), id(2)], true, || vec![usize::MAX; 4]);
        assert_eq!(order, [id(0), id(3), id(1), id(2)]);
    }
}
