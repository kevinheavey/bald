//! Section merging on every thread, for the ordinary order of atoms.
//!
//! Each run of files gathers its atoms by output section, which costs most
//! of the merge: one look at every input section. One thread per output
//! section then adds up the offsets, which depend on all atoms before, and
//! each run stores its atoms' placements.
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
struct Group<'a> {
    first: &'a MachoSection,
    names: (&'a str, &'a str),
    rows: Vec<Row>,
}

struct Run<'a> {
    groups: Vec<Group<'a>>,
    folded: Vec<(AtomId, AtomId)>,
    frames: u64,
}

const ATTRIBUTES: u32 = macho::S_ATTR_PURE_INSTRUCTIONS | macho::S_ATTR_SOME_INSTRUCTIONS;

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
    let runs: Vec<Run<'_>> = par
        .chunks(&files, length)
        .map(|files| gather(objects, files, folds, live, separate_cstrings, routing))
        .collect::<Option<_>>()?;

    // Output sections stand in the order of their first atoms.
    let mut output: Vec<OutSec> = Vec::new();
    let mut by_name = FxHashMap::default();
    let mut members: Vec<Vec<&Group<'_>>> = Vec::new();
    // Of each run's groups, the output section and the first of its parts.
    let mut spans: Vec<Vec<(usize, usize)>> = Vec::with_capacity(runs.len());
    let mut counts: Vec<usize> = Vec::new();
    for run in &runs {
        let mut own = Vec::with_capacity(run.groups.len());
        for group in &run.groups {
            let index = *by_name.entry(group.names).or_insert_with(|| {
                output.push(super::output_section(group.first, group.names));
                members.push(Vec::new());
                counts.push(0);
                output.len() - 1
            });
            if output[index].flags & macho::SECTION_TYPE != group.first.flags & macho::SECTION_TYPE {
                return None;
            }
            own.push((index, counts[index]));
            counts[index] += group.rows.len();
            members[index].push(group);
        }
        spans.push(own);
    }

    let slack = if incremental {
        let code: Vec<u64> = (runs.iter().flat_map(|run| &run.groups).flat_map(|group| &group.rows))
            .filter(|row| row.flags & macho::S_ATTR_PURE_INSTRUCTIONS != 0)
            .map(|row| row.size)
            .collect();
        super::slack(objects, runs.iter().map(|run| run.frames).sum(), &code)
    } else {
        Default::default()
    };
    par.iter_mut(&mut output).zip(&members).zip(&counts).with_max_len(1).try_for_each(|((out, groups), &count)| {
        let roomy = incremental && !bounded.contains(&(out.segname.as_str(), out.sectname.as_str()));
        out.parts.reserve_exact(count);
        let mut end = 0u64;
        for row in groups.iter().flat_map(|group| &group.rows) {
            let mask = (1u64 << row.align_pow2) - 1;
            let offset = end.checked_add(u64::from(row.modulus).wrapping_sub(end) & mask)?;
            let slot = if roomy {
                bald_macho_core::incremental_atom_slot(&out.segname, &out.sectname, row.flags, row.size, slack)
            } else {
                row.size
            };
            end = offset.checked_add(slot)?;
            out.align_pow2 = out.align_pow2.max(u32::from(row.align_pow2));
            out.flags |= row.flags & ATTRIBUTES;
            out.parts.push((row.atom, offset));
        }
        out.extent = end.into();
        Some(())
    })?;

    let total = objects.iter().map(|object| object.sections.len()).sum::<usize>();
    let empty = par.into_iter(0..total).map(|_| None).collect();
    let entries = RaggedTable::from_entries(objects.iter().map(|object| object.sections.len()), empty);
    let mut placements = MachoPlacements { entries };
    let mut tables = Tables::new(&mut placements, &files);
    par.chunks_mut(&mut tables.0, length).zip(&runs).zip(&spans).for_each(|((tables, run), spans)| {
        for (group, &(index, start)) in run.groups.iter().zip(spans) {
            let out_sec = OutputSectionId::from_usize_unchecked(index);
            let parts = &output[index].parts[start..start + group.rows.len()];
            store(tables, parts.iter().map(|&(atom, offset)| (atom, Some(Placement { out_sec, offset }))));
        }
    });
    // A folded atom takes its representative's place, unless that one is
    // folded itself: then the order they are taken in counts.
    let shared: Option<Vec<Vec<Option<Placement>>>> = par
        .iter(&runs)
        .map(|run| {
            (run.folded.iter())
                .map(|&(_, representative)| {
                    let place = placements.get(representative);
                    (place.is_some() || !folds.contains_key(&representative)).then_some(place)
                })
                .collect()
        })
        .collect();
    if let Some(shared) = shared {
        let mut tables = Tables::new(&mut placements, &files);
        par.chunks_mut(&mut tables.0, length).zip(&runs).zip(&shared).for_each(|((tables, run), places)| {
            store(tables, run.folded.iter().zip(places).map(|(&(atom, _), &place)| (atom, place)));
        });
    } else {
        super::place_folded(&mut placements, folds);
    }
    super::place_within(&mut placements, offsets);
    par.into_iter(runs).for_each(drop);
    Some(super::Plan { output, placements, symbol_order: None })
}

fn gather<'a>(
    objects: &'a [MachoObject],
    files: &[usize],
    folds: &Folds,
    live: Option<&LiveSections>,
    separate_cstrings: bool,
    routing: &'a Routing,
) -> Option<Run<'a>> {
    let mut run = Run { groups: Vec::new(), folded: Vec::new(), frames: 0 };
    let mut by_input = FxHashMap::default();
    let mut by_name = FxHashMap::default();
    let mut previous = None;
    for &file in files {
        for (index, section) in objects[file].sections.iter().enumerate() {
            let atom = AtomId::from_indices_unchecked(file, index);
            if let Some(&representative) = folds.get(&atom) {
                run.folded.push((atom, representative));
                continue;
            }
            if super::is_dropped(section) || live.is_some_and(|live| live.get(atom) != Some(true)) {
                continue;
            }
            // One pass places huge zero-fill sections last, and reports
            // alignments and sizes that no address satisfies.
            if section.size >= 1 << 30 || section.align_pow2 >= 32 {
                return None;
            }
            let key = super::input_key(section);
            let slot = match previous {
                Some((prior, slot)) if prior == key => slot,
                _ => *by_input.entry(key).or_insert_with(|| {
                    let names = super::section_names(section, separate_cstrings, routing);
                    *by_name.entry(names).or_insert_with(|| {
                        run.groups.push(Group { first: section, names, rows: Vec::new() });
                        run.groups.len() - 1
                    })
                }),
            };
            previous = Some((key, slot));
            let group = &mut run.groups[slot];
            if (group.first.flags ^ section.flags) & macho::SECTION_TYPE != 0 {
                return None;
            }
            if super::is_frames(section) {
                run.frames += section.size;
            }
            group.rows.push(Row {
                atom,
                size: section.size,
                modulus: section.alignment_padding(0) as u32,
                flags: section.flags,
                align_pow2: section.align_pow2 as u8,
            });
        }
    }
    Some(run)
}

/// Each file's placements, in the order of the files.
struct Tables<'a>(Vec<(usize, &'a mut [Option<Placement>])>);

impl<'a> Tables<'a> {
    fn new(placements: &'a mut MachoPlacements, files: &[usize]) -> Self {
        let mut rows: Vec<_> = placements.entries.iter_mut().map(Some).collect();
        Self(files.iter().map(|&file| (file, rows[file].take().expect("each file once"))).collect())
    }
}

/// Store `places`, whose atoms' files follow the order of `tables`.
fn store(tables: &mut [(usize, &mut [Option<Placement>])], places: impl Iterator<Item = (AtomId, Option<Placement>)>) {
    let mut at = 0;
    for (atom, place) in places {
        while tables[at].0 != atom.object().index() {
            at += 1;
        }
        tables[at].1[atom.section().index()] = place;
    }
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
