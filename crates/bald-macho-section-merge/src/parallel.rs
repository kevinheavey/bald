//! Section merging on every thread, for the ordinary order of atoms.
//!
//! Each run of files gathers its atoms by output section, which costs most
//! of the merge: one look at every input section. One thread per output
//! section then adds up the offsets, which depend on all atoms before. Each
//! run knows what became of its input sections, which gives their placements.
use bald_macho_atoms::Folds;
use bald_macho_core::{MachoPlacements, OutSec, Placement};
use bald_macho_ids::{AtomId, OutputSectionId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_live_state::LiveSections;
use bald_macho_section_renames::Routing;
use bald_macho_types as macho;
use bald_ragged_table::RaggedTable;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

struct Row {
    atom: AtomId,
    size: u64,
    modulus: u32,
    flags: u32,
    align_pow2: u8,
}

/// One run's atoms for one output section.
struct Group {
    /// The section flags of the first.
    flags: u32,
    rows: Vec<Row>,
}

/// What becomes of an input section.
#[derive(Clone, Copy)]
enum Spot {
    /// It gets no place.
    None,
    Folded,
    /// It is this row of this group.
    Row(u32, u32),
}

struct Run {
    groups: Vec<Group>,
    /// Of each section of its files.
    spots: Vec<Spot>,
    /// Whether an atom is folded into one that is folded itself.
    chained: bool,
    frames: u64,
}

/// What [`super::merge`] places without an order file or a profile. `None`
/// when the inputs need its one-by-one pass: sections of different types in
/// one output section, huge ones, or an error to report.
pub fn merge(
    par: &bald_par::Par,
    objects: &[MachoObject],
    (folds, offsets): (&Folds, &[(AtomId, u64)]),
    live: Option<&LiveSections>,
    (incremental, bounded): (bool, &[(&str, &str)]),
    (separate_cstrings, routing): (bool, &Routing),
) -> Option<super::Plan> {
    let files = bald_macho_order_file::files(objects).unwrap_or_else(|| (0..objects.len()).collect());
    let length = objects.len().div_ceil(8 * rayon::current_num_threads()).max(1);
    let rules = Rules { folds, live, separate_cstrings, routing };
    let runs: Vec<Run> =
        par.chunks(&files, length).map(|files| gather(objects, files, rules)).collect::<Option<_>>()?;
    let Joined { mut output, members, counts, spans } = join(objects, &runs, rules)?;
    let slack = if incremental {
        let code: Vec<u64> = (runs.iter().flat_map(|run| &run.groups).flat_map(|group| &group.rows))
            .filter(|row| row.flags & macho::S_ATTR_PURE_INSTRUCTIONS != 0)
            .map(|row| row.size)
            .collect();
        super::slack(objects, runs.iter().map(|run| run.frames).sum(), &code)
    } else {
        Default::default()
    };
    fill(par, &mut output, &members, &counts, &super::Room { incremental, bounded, slack })?;
    // With chains, the order in which folded atoms are placed counts.
    let chained = runs.iter().any(|run| run.chained);
    let homes = homes(objects, &files, length);
    let sources =
        Sources { homes: &homes, runs: &runs, spans: &spans, output: &output, folds: (!chained).then_some(folds) };
    let entries = table(par, objects, length, &sources);
    let lengths = objects.iter().map(|object| object.sections.len());
    let mut placements = MachoPlacements { entries: RaggedTable::from_entries(lengths, entries) };
    if chained {
        super::place_folded(&mut placements, folds.iter());
    }
    super::place_within(&mut placements, offsets);
    par.into_iter(runs).for_each(drop);
    Some(super::Plan { output, placements, symbol_order: None })
}

/// What decides where an atom goes.
#[derive(Clone, Copy)]
struct Rules<'a> {
    folds: &'a Folds,
    live: Option<&'a LiveSections>,
    separate_cstrings: bool,
    routing: &'a Routing<'a>,
}

fn gather<'a>(objects: &'a [MachoObject], files: &[usize], rules: Rules<'a>) -> Option<Run> {
    let mut run = Run { groups: Vec::new(), spots: Vec::new(), chained: false, frames: 0 };
    let mut routes = super::Routes::default();
    for &file in files {
        gather_file(&mut run, &mut routes, file, sections(objects, file), rules)?;
    }
    Some(run)
}

#[inline]
fn sections<'a>(objects: &'a [MachoObject], file: usize) -> &'a [MachoSection] {
    &objects[file].sections
}

fn gather_file<'a>(
    run: &mut Run,
    routes: &mut super::Routes<'a>,
    file: usize,
    sections: &'a [MachoSection],
    rules: Rules<'a>,
) -> Option<()> {
    for (index, section) in sections.iter().enumerate() {
        let spot = visit(run, routes, AtomId::from_indices_unchecked(file, index), section, rules)?;
        run.spots.push(spot);
    }
    Some(())
}

/// What becomes of one section.
#[inline]
fn visit<'a>(
    run: &mut Run,
    routes: &mut super::Routes<'a>,
    atom: AtomId,
    section: &'a MachoSection,
    rules: Rules<'a>,
) -> Option<Spot> {
    if rules.folds.contains_key(&atom) {
        run.chained |= is_chained(rules.folds, atom);
        return Some(Spot::Folded);
    }
    if super::is_dropped(section) || rules.live.is_some_and(|live| live.get(atom) != Some(true)) {
        return Some(Spot::None);
    }
    if super::is_frames(section) {
        run.frames += section.size;
    }
    let group = routes.find(section, rules.separate_cstrings, rules.routing);
    add(&mut run.groups, group, atom, section)
}

/// Whether an atom's representative is folded itself.
#[cold]
fn is_chained(folds: &Folds, atom: AtomId) -> bool {
    folds.get(&atom).is_some_and(|to| folds.contains_key(to))
}

/// Add an atom to the group `index`, and start that if it isn't there.
#[inline]
fn add(groups: &mut Vec<Group>, index: usize, atom: AtomId, section: &MachoSection) -> Option<Spot> {
    // One pass places huge zero-fill sections last, and reports
    // alignments and sizes that no address satisfies.
    if section.size >= 0x4000_0000 || section.align_pow2 >= 32 {
        return None;
    }
    if index == groups.len() {
        groups.push(Group { flags: section.flags, rows: Vec::new() });
    }
    let group = &mut groups[index];
    if (group.flags ^ section.flags) & macho::SECTION_TYPE != 0 {
        return None;
    }
    let spot = Spot::Row(index as u32, group.rows.len() as u32);
    group.rows.push(Row {
        atom,
        size: section.size,
        modulus: section.alignment_modulus() as u32,
        flags: section.flags,
        align_pow2: section.align_pow2 as u8,
    });
    Some(spot)
}

/// The output sections, still without atoms.
#[derive(Default)]
struct Joined<'r> {
    /// In the order of their first atoms.
    output: Vec<OutSec>,
    /// The groups that go into each.
    members: Vec<Vec<&'r Group>>,
    /// The number of atoms in each.
    counts: Vec<usize>,
    /// Of each run's groups, the output section and the first of its parts.
    spans: Vec<Vec<(usize, usize)>>,
}

fn join<'r>(objects: &[MachoObject], runs: &'r [Run], rules: Rules) -> Option<Joined<'r>> {
    let mut joined = Joined::default();
    let mut by_name = FxHashMap::default();
    for run in runs {
        let mut own = Vec::with_capacity(run.groups.len());
        for group in &run.groups {
            let first = super::input(objects, group.rows[0].atom);
            let names = super::section_names(first, rules.separate_cstrings, rules.routing);
            let index = *by_name.entry(names).or_insert(joined.output.len());
            own.push(admit(&mut joined, index, group, first, names)?);
        }
        joined.spans.push(own);
    }
    Some(joined)
}

/// Put a group behind the others in the output section `index`, and start that if it isn't there.
fn admit<'r>(
    joined: &mut Joined<'r>,
    index: usize,
    group: &'r Group,
    first: &MachoSection,
    names: (&str, &str),
) -> Option<(usize, usize)> {
    if index == joined.output.len() {
        joined.output.push(super::output_section(first, names));
        joined.members.push(Vec::new());
        joined.counts.push(0);
    }
    if (joined.output[index].flags ^ group.flags) & macho::SECTION_TYPE != 0 {
        return None;
    }
    let start = joined.counts[index];
    joined.counts[index] = start + group.rows.len();
    joined.members[index].push(group);
    Some((index, start))
}

/// Give the atoms their offsets, on a thread for each output section.
fn fill(
    par: &bald_par::Par,
    output: &mut [OutSec],
    members: &[Vec<&Group>],
    counts: &[usize],
    room: &super::Room<'_>,
) -> Option<()> {
    par.iter_mut(output)
        .zip(members)
        .zip(counts)
        .with_max_len(1)
        .try_for_each(|((out, groups), &count)| fill_one(out, groups, count, room))
}

fn fill_one(out: &mut OutSec, groups: &[&Group], count: usize, room: &super::Room<'_>) -> Option<()> {
    let roomy = room.grows(out);
    out.parts.reserve_exact(count);
    for group in groups {
        for row in &group.rows {
            let slot = room.slot(roomy, out, row.flags, row.size);
            let seat = super::Seat {
                modulus: u64::from(row.modulus),
                align_pow2: u32::from(row.align_pow2),
                flags: row.flags,
            };
            super::append(out, row.atom, seat, slot)?;
        }
    }
    Some(())
}

/// The run of each file, and where its spots start there.
fn homes(objects: &[MachoObject], files: &[usize], length: usize) -> Vec<(usize, usize)> {
    let mut homes = vec![(0, 0); objects.len()];
    let mut run = 0;
    let mut start = 0;
    let mut left = length;
    for &file in files {
        if left == 0 {
            (run, start, left) = (run + 1, 0, length);
        }
        homes[file] = (run, start);
        start += objects[file].sections.len();
        left -= 1;
    }
    homes
}

/// What the places of atoms follow from.
struct Sources<'r> {
    /// Of each file, as [`homes`] gives it.
    homes: &'r [(usize, usize)],
    runs: &'r [Run],
    spans: &'r [Vec<(usize, usize)>],
    output: &'r [OutSec],
    /// If folded atoms get the places of others here.
    folds: Option<&'r Folds>,
}

impl Sources<'_> {
    /// The place of an atom that isn't folded.
    #[inline]
    fn own(&self, run: usize, spot: Spot) -> Option<Placement> {
        let Spot::Row(group, row) = spot else { return None };
        let (index, first) = self.spans[run][group as usize];
        let (_, offset) = self.output[index].parts[first + row as usize];
        Some(Placement { out_sec: OutputSectionId::from_usize_unchecked(index), offset })
    }

    #[cold]
    fn folded(&self, atom: AtomId) -> Option<Placement> {
        let to = self.folds?.get(&atom)?;
        let (run, start) = self.homes[to.object().index()];
        self.own(run, self.runs[run].spots[start + to.section().index()])
    }

    /// Add the places of the sections of `file`.
    fn file(&self, file: usize, sections: usize, places: &mut Vec<Option<Placement>>) {
        let (run, start) = self.homes[file];
        for (section, &spot) in self.runs[run].spots[start..start + sections].iter().enumerate() {
            places.push(if let Spot::Folded = spot {
                self.folded(AtomId::from_indices_unchecked(file, section))
            } else {
                self.own(run, spot)
            });
        }
    }
}

/// The places of all input sections, file by file, in parts of `length` files.
fn table(par: &bald_par::Par, objects: &[MachoObject], length: usize, sources: &Sources<'_>) -> Vec<Option<Placement>> {
    let parts = par
        .chunks(objects, length)
        .enumerate()
        .map(|(part, objects)| {
            let mut places = Vec::with_capacity(objects.iter().map(|object| object.sections.len()).sum());
            for (at, object) in objects.iter().enumerate() {
                sources.file(part * length + at, object.sections.len(), &mut places);
            }
            places
        })
        .collect();
    bald_parallel_write::par_flatten(par, parts)
}

#[test]
fn many_threads_place_atoms_as_one_does() {
    let mut objects: Vec<MachoObject> = (0..60u32)
        .map(|file| {
            let mut object = MachoObject::empty(macho::CPU_TYPE_ARM64);
            object.sections = (0..file * 7 % 40)
                .map(|index| {
                    let mut section = MachoObject::empty(macho::CPU_TYPE_ARM64).sections.remove(0);
                    if (file + index) % 3 == 0 {
                        section.sectname = section.segname;
                    }
                    section.size = u64::from(index * file % 23);
                    section.align_pow2 = index % 5;
                    section.alignment_offset = u64::from(file % 4);
                    section
                })
                .collect();
            object
        })
        .collect();
    let header = bald_macho_core::HeaderOptions::default();
    let routing = Routing::new(&header).unwrap();
    let id = AtomId::from_indices_unchecked;
    let atoms: Vec<_> = (0..objects.len())
        .flat_map(|file| (0..objects[file].sections.len()).map(move |index| id(file, index)))
        .collect();
    // Representatives kept, dead and, in the second round, folded.
    for chained in [false, true] {
        let folds: Folds = (atoms.iter().enumerate())
            .filter(|(at, _)| at % 5 == 0 && at + 3 < atoms.len())
            .map(|(at, &atom)| (atom, atoms[if chained && at == 10 { at + 5 } else { at + 3 }]))
            .collect();
        let rows: Vec<Vec<bool>> = (objects.iter().enumerate())
            .map(|(file, object)| (0..object.sections.len()).map(|index| (file + index) % 11 != 0).collect())
            .collect();
        let live = LiveSections::from_rows(&rows);
        for reversed in [false, true] {
            for (at, object) in objects.iter_mut().enumerate() {
                object.layout_order = if reversed { 100 - at as u32 } else { 0 };
            }
            for incremental in [false, true] {
                let offsets = [(atoms[0], 4)];
                bald_test_support_par::par(|par| {
                    let ordinary = (&folds, &offsets[..]);
                    let room = (incremental, &[("__TEXT", "__TEXT")][..]);
                    let one =
                        super::merge(par, super::Ordering::default(), &objects, ordinary, Some(&live), room, &header);
                    let one = one.unwrap();
                    let many = merge(par, &objects, ordinary, Some(&live), room, (false, &routing)).unwrap();
                    assert_eq!(one.output.len(), many.output.len());
                    for (one, many) in one.output.iter().zip(&many.output) {
                        assert_eq!((&one.segname, &one.sectname), (&many.segname, &many.sectname));
                        assert_eq!((one.flags, one.align_pow2), (many.flags, many.align_pow2));
                        assert_eq!(one.extent.allocated(), many.extent.allocated());
                        assert_eq!(one.parts, many.parts);
                    }
                    let place = |plan: &super::Plan, atom| {
                        plan.placements.get(atom).map(|place| (place.out_sec.index(), place.offset))
                    };
                    for &atom in &atoms {
                        assert_eq!(place(&one, atom), place(&many, atom));
                    }
                });
            }
        }
    }
}
