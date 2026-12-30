//! Mach-O section merging: which output section each atom goes to, and where.
use anyhow::Result;
use bald_macho_atoms::Folds;
use bald_macho_core::{MachoPlacements, OutSec, Placement};
use bald_macho_ids::{AtomId, OutputSectionId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_live_state::LiveSections;
use bald_symbol_pattern::bytes::BytePattern;
use rustc_hash::FxHashMap;

mod balanced;
mod parallel;

pub struct Plan {
    pub output: Vec<OutSec>,
    pub placements: MachoPlacements,
    /// `--print-symbol-order`'s text: see `symbol_order`.
    pub symbol_order: Option<Vec<u8>>,
}

#[derive(Default)]
pub struct Ordering<'a> {
    pub order_file: Option<&'a [BytePattern]>,
    pub profiled: bool,
    pub print_order: bool,
    pub balanced: Option<&'a bald_balanced_order_types::BalancedOrder>,
}

pub fn merge(
    par: &bald_par::Par,
    Ordering { order_file, profiled, print_order, balanced }: Ordering<'_>,
    objects: &[MachoObject],
    (folds, offsets): (&Folds, &[(AtomId, u64)]),
    live: Option<&LiveSections>,
    (incremental, bounded): (bool, &[(&str, &str)]),
    header: &bald_macho_core::HeaderOptions,
) -> Result<Plan> {
    use rayon::prelude::*;
    let routing = bald_macho_section_renames::Routing::new(header)?;
    let atoms = || objects.iter().map(|object| object.sections.len()).sum::<usize>();
    if order_file.is_none_or(<[_]>::is_empty)
        && balanced.is_none()
        && !profiled
        && !print_order
        && rayon::current_num_threads() > 1
        && atoms() >= MANY_ATOMS
        && let Some(plan) = parallel::merge(
            par,
            objects,
            (folds, offsets),
            live,
            (incremental, bounded),
            (header.separate_cstring_literals, &routing),
        )
    {
        return Ok(plan);
    }
    let mut visit = bald_macho_order_file::order(order_file, objects);
    let placed = if let Some(options) = balanced {
        balanced::order(par, options, objects, folds, live, visit.unpinned_mut())?
    } else if profiled {
        bald_macho_call_graph_order::order(objects, folds, live, &mut visit)?
    } else {
        0
    };
    let symbol_order = print_order.then(|| symbol_order(objects, &visit.unpinned()[..placed]));
    let section_for = |atom: &AtomId| &objects[atom.object().index()].sections[atom.section().index()];
    let select = |atom: &AtomId| !should_skip(section_for(atom), folds, live, *atom);
    // Keep the order file and profile order in place. A parallel pass
    // needs only one predicate result per atom.
    let mut kept = visit.into_atoms();
    if rayon::current_num_threads() == 1 {
        kept.retain(select);
    } else {
        let selected: Vec<_> = par.iter(&kept).map(select).collect();
        let mut selected = selected.into_iter();
        kept.retain(|_| selected.next().expect("one result per atom"));
    }
    let large_zerofill = |atom: &AtomId| {
        let section = section_for(atom);
        section.size >= 1 << 30 && bald_macho_types::is_zerofill_type(section.flags)
    };
    if order_file.is_none() && kept.iter().any(large_zerofill) {
        kept.sort_by_key(large_zerofill);
    }
    // DWARF frames get slack only while they stay small enough for compact
    // unwind to name, which the recorded state decides the same way.
    let slack = if incremental {
        let mut frames = 0u64;
        let mut code = Vec::new();
        for section in kept.iter().map(section_for) {
            if is_frames(section) {
                frames += section.size;
            }
            // Code takes the roomiest slots that keep it within a branch's reach.
            if section.flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS != 0 {
                code.push(section.size);
            }
        }
        slack(objects, frames, &code)
    } else {
        bald_incremental_slots::IncrementalSlack::default()
    };
    let sections = kept.iter().map(section_for);
    let bounded =
        reached(if incremental { bounded } else { &[] }, sections, header.separate_cstring_literals, &routing);
    let room = Room { incremental, bounded: &bounded, slack };
    let (output, mut placements) = settle(objects, &kept, (header.separate_cstring_literals, &routing), &room)?;
    place_folded(&mut placements, folds.iter());
    place_within(&mut placements, offsets);
    Ok(Plan { output, placements, symbol_order })
}

/// The names in `bounded` that one of `sections` goes to. Every atom looks through them, and `-sectcreate` can
/// add thousands that no atom goes to.
fn reached<'a>(
    bounded: &[(&'a str, &'a str)],
    sections: impl Iterator<Item = &'a MachoSection>,
    separate: bool,
    routing: &'a bald_macho_section_renames::Routing,
) -> Vec<(&'a str, &'a str)> {
    // A few are quicker to look through than to select.
    if bounded.len() <= 16 {
        return bounded.to_vec();
    }
    let mut routes = Routes::default();
    for section in sections {
        routes.find(section, separate, routing);
    }
    let names: rustc_hash::FxHashSet<_> = bounded.iter().copied().collect();
    names.into_iter().filter(|name| routes.by_name.contains_key(name)).collect()
}

/// The slots of an incremental image.
struct Room<'a> {
    incremental: bool,
    bounded: &'a [(&'a str, &'a str)],
    slack: bald_incremental_slots::IncrementalSlack,
}

impl Room<'_> {
    /// Whether atoms get slots to grow into. In a section with `section$` bounds, those would span the gaps.
    #[inline]
    fn grows(&self, out: &OutSec) -> bool {
        self.incremental && !self.bounded.contains(&(out.segname.as_str(), out.sectname.as_str()))
    }

    /// The room for an atom of `size` bytes in `out`, which `grows` or does not.
    #[inline]
    fn slot(&self, grows: bool, out: &OutSec, flags: u32, size: u64) -> u64 {
        if grows {
            bald_macho_core::incremental_atom_slot(&out.segname, &out.sectname, flags, size, self.slack)
        } else {
            size
        }
    }
}

/// Which output section takes each input: one for each pair of names, in the order of the first inputs.
#[derive(Default)]
struct Routes<'a> {
    previous: Option<(InputKey, usize)>,
    /// Different inputs can still reach the same output through a rename or literal folding.
    by_input: FxHashMap<InputKey, usize>,
    by_name: FxHashMap<(&'a str, &'a str), usize>,
}

impl<'a> Routes<'a> {
    /// The index of the output section for `section`. If there is none yet, it is the number of those that there are.
    #[inline]
    fn find(
        &mut self,
        section: &'a MachoSection,
        separate: bool,
        routing: &'a bald_macho_section_renames::Routing,
    ) -> usize {
        let key = input_key(section);
        if let Some((prior, index)) = self.previous
            && prior == key
        {
            return index;
        }
        let index = self.look_up(key, section, separate, routing);
        self.previous = Some((key, index));
        index
    }

    /// Out of line, so that `find` is short enough to inline: most inputs have the names of the one before.
    #[inline(never)]
    fn look_up(
        &mut self,
        key: InputKey,
        section: &'a MachoSection,
        separate: bool,
        routing: &'a bald_macho_section_renames::Routing,
    ) -> usize {
        if let Some(&index) = self.by_input.get(&key) {
            return index;
        }
        let next = self.by_name.len();
        let index = *self.by_name.entry(section_names(section, separate, routing)).or_insert(next);
        self.by_input.insert(key, index);
        index
    }
}

/// Start the output section `index` if it isn't there.
#[inline]
fn add(
    output: &mut Vec<OutSec>,
    index: usize,
    first: &MachoSection,
    separate: bool,
    routing: &bald_macho_section_renames::Routing,
) {
    if index == output.len() {
        output.push(output_section(first, section_names(first, separate, routing)));
    }
}

enum Misfit {
    Type,
    Alignment,
    Size,
}

/// Put an atom at the end of `out` and return its offset.
#[inline]
fn place(out: &mut OutSec, atom: AtomId, section: &MachoSection, room: &Room<'_>) -> Result<u64, Misfit> {
    let (theirs, ours) = (out.flags & bald_macho_types::SECTION_TYPE, section.flags & bald_macho_types::SECTION_TYPE);
    if theirs != ours && !section.compatible_type(out.flags) {
        return Err(Misfit::Type);
    }
    if section.align_pow2 >= u64::BITS {
        return Err(Misfit::Alignment);
    }
    let slot = room.slot(room.grows(out), out, section.flags, section.size);
    let seat = Seat { modulus: section.alignment_modulus(), align_pow2: section.align_pow2, flags: section.flags };
    append(out, atom, seat, slot).ok_or(Misfit::Size)
}

fn input<'a>(objects: &'a [MachoObject<'_>], atom: AtomId) -> &'a MachoSection {
    &objects[atom.object().index()].sections[atom.section().index()]
}

/// Give the atoms places in this order.
fn settle(
    objects: &[MachoObject],
    kept: &[AtomId],
    (separate, routing): (bool, &bald_macho_section_renames::Routing),
    room: &Room<'_>,
) -> Result<(Vec<OutSec>, MachoPlacements)> {
    let mut output = Vec::new();
    let mut routes = Routes::default();
    let mut placements = MachoPlacements::new(objects.iter().map(|object| object.sections.len()));
    for &atom in kept {
        let section = input(objects, atom);
        let index = routes.find(section, separate, routing);
        add(&mut output, index, section, separate, routing);
        let offset = match place(&mut output[index], atom, section, room) {
            Ok(offset) => offset,
            Err(misfit) => return Err(refusal(misfit, &objects[atom.object().index()], &output[index], section.flags)),
        };
        placements.set(atom, Some(Placement { out_sec: OutputSectionId::from_usize_unchecked(index), offset }));
    }
    Ok((output, placements))
}

#[cold]
fn refusal(misfit: Misfit, object: &MachoObject, out: &OutSec, flags: u32) -> anyhow::Error {
    match misfit {
        Misfit::Type => anyhow::anyhow!(
            "{}: section ({},{}) has conflicting section types {:#x} and {:#x}",
            object.name,
            out.segname,
            out.sectname,
            out.flags & bald_macho_types::SECTION_TYPE,
            flags & bald_macho_types::SECTION_TYPE,
        ),
        Misfit::Alignment => anyhow::anyhow!("Mach-O input-section alignment exponent is too large"),
        Misfit::Size => anyhow::anyhow!("merged Mach-O output section exceeds u64"),
    }
}

const ATTRIBUTES: u32 = bald_macho_types::S_ATTR_PURE_INSTRUCTIONS | bald_macho_types::S_ATTR_SOME_INSTRUCTIONS;

/// What an atom asks of its place: an address that leaves the same remainder
/// as `modulus`, and the section's attributes.
struct Seat {
    modulus: u64,
    align_pow2: u32,
    flags: u32,
}

/// Give `atom` the next place in `out` that suits it, with `slot` bytes of
/// room, and return its offset. `None` if the section outgrows `u64`.
#[inline]
fn append(out: &mut OutSec, atom: AtomId, seat: Seat, slot: u64) -> Option<u64> {
    let end = out.extent.allocated();
    let mask = 1u64.checked_shl(seat.align_pow2)? - 1;
    let offset = end.checked_add(seat.modulus.wrapping_sub(end) & mask)?;
    out.extent = offset.checked_add(slot)?.into();
    out.align_pow2 = out.align_pow2.max(seat.align_pow2);
    out.flags |= seat.flags & ATTRIBUTES;
    out.parts.push((atom, offset));
    Some(offset)
}

/// Input sections from which threads repay starting them.
const MANY_ATOMS: usize = 1 << 14;

/// Give each folded atom the place of its representative.
fn place_folded(placements: &mut MachoPlacements, folds: impl Iterator<Item = (AtomId, AtomId)>) {
    for (atom, representative) in folds {
        placements.set(atom, placements.get(representative));
    }
}

/// Move the atoms folded into the middle of their representatives.
fn place_within(placements: &mut MachoPlacements, offsets: &[(AtomId, u64)]) {
    for &(atom, within) in offsets {
        if let Some(place) = placements.get(atom) {
            placements.set(atom, Some(Placement { offset: place.offset + within, ..place }));
        }
    }
}

fn is_frames(section: &MachoSection) -> bool {
    section.in_segment(bald_macho_types::Segment::Text) && section.is_section(bald_macho_types::SectionKind::EhFrame)
}

fn slack(objects: &[MachoObject], frames: u64, code: &[u64]) -> bald_incremental_slots::IncrementalSlack {
    let arm64 = objects.first().is_some_and(|object| object.cputype == bald_macho_types::CPU_TYPE_ARM64);
    bald_incremental_slots::IncrementalSlack {
        frames: bald_macho_core::eh_frame_slack(frames),
        code: bald_incremental_slots::incremental_code_level(code, arm64),
    }
}

/// ld64.lld's `--print-symbol-order`: the names defined in each atom the
/// profile or compression ordering placed, in placement order, each file's in symbol
/// table order. Empty when no profile placed anything. Atoms dead stripping
/// removed are not placed and so not listed, where LLD 23 still lists them.
fn symbol_order(objects: &[MachoObject], placed: &[AtomId]) -> Vec<u8> {
    let slots: FxHashMap<AtomId, usize> = placed.iter().enumerate().map(|(slot, &atom)| (atom, slot)).collect();
    let mut files: Vec<usize> = placed.iter().map(|atom| atom.object().index()).collect();
    files.sort_unstable();
    files.dedup();
    let mut names: Vec<Vec<&[u8]>> = vec![Vec::new(); placed.len()];
    for file in files {
        let object = &objects[file];
        for (index, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_defined_sect()
                && let Some(&slot) = slots.get(&AtomId::from_indices_unchecked(file, object.sym_sect[index].index()))
            {
                names[slot].push(object.sym_name(symbol));
            }
        }
    }
    let mut text = Vec::new();
    for name in names.into_iter().flatten() {
        text.extend_from_slice(name);
        text.push(b'\n');
    }
    text
}

/// Input the linker reads but does not copy.
fn is_dropped(section: &MachoSection) -> bool {
    use bald_macho_types::Segment;
    (section.in_segment(Segment::Ld) || section.in_segment(Segment::Llvm) || section.in_segment(Segment::Dwarf))
        || section.is_section(bald_macho_types::SectionKind::CompactUnwind)
        || section.is_addrsig()
}

fn should_skip(section: &MachoSection, folds: &Folds, live: Option<&LiveSections>, atom: AtomId) -> bool {
    is_dropped(section) || folds.contains_key(&atom) || live.is_some_and(|sections| sections.get(atom) != Some(true))
}

fn output_section(section: &MachoSection, (segment, name): (&str, &str)) -> OutSec {
    OutSec {
        segname: segment.to_owned(),
        sectname: name.to_owned(),
        flags: section.flags,
        align_pow2: section.align_pow2,
        extent: 0u64.into(),
        addr: 0,
        offset: 0,
        zerofill: section.is_zerofill(),
        reserved1: 0,
        reserved2: 0,
        parts: Vec::new(),
    }
}

// String literals can be routed differently from regular sections with
// the same names. No other flag affects section_names.
type InputKey = ([u8; 16], [u8; 16], bool);

fn input_key(section: &MachoSection) -> InputKey {
    (section.segname.field(), section.sectname.field(), section.sect_type() == bald_macho_types::S_CSTRING_LITERALS)
}

fn section_names<'a>(
    section: &'a MachoSection,
    separate: bool,
    routing: &'a bald_macho_section_renames::Routing,
) -> (&'a str, &'a str) {
    let names = match (section.segname.as_str(), section.sectname.as_str()) {
        ("__TEXT", "__StaticInit") => ("__TEXT", "__text"),
        ("__IMPORT", "__pointers") => ("__DATA", "__nl_symbol_ptr"),
        (segment, name) if section.sect_type() == bald_macho_types::S_CSTRING_LITERALS => {
            bald_macho_literal_fold::literal_names(segment, name, separate)
        }
        names => names,
    };
    if routing.active() { routing.input(names.0, names.1) } else { routing.unrouted(names.0, names.1) }
}

#[test]
fn a_literal_and_a_regular_section_with_the_same_names_need_separate_routing() {
    let first = &MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64).sections[0];
    let second = &mut MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64).sections[0];
    second.flags = bald_macho_types::S_CSTRING_LITERALS;
    assert_ne!(input_key(first), input_key(second));

    let renames = [["__TEXT", "__cstring", "__DATA", "__custom"].map(String::from)];
    let header = bald_macho_core::HeaderOptions { section_renames: &renames, ..Default::default() };
    let routing = bald_macho_section_renames::Routing::new(&header).unwrap();
    assert_eq!(section_names(first, false, &routing), ("__TEXT", "__text"));
    assert_eq!(section_names(second, false, &routing), ("__DATA", "__custom"));
    let empty = bald_macho_core::HeaderOptions::default();
    let plain = bald_macho_section_renames::Routing::new(&empty).unwrap();
    assert_eq!(section_names(second, false, &plain), ("__TEXT", "__cstring"));
    assert_eq!(section_names(second, true, &routing), ("__TEXT", "__text"));

    second.flags = 0;
    assert_eq!(input_key(first), input_key(second));
    second.sectname = first.segname;
    assert_ne!(input_key(first), input_key(second));
}

#[test]
fn renaming_one_input_onto_another_keeps_the_first_use_order() {
    let mut objects = [1, 2, 3].map(|size| {
        let mut file = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64);
        file.sections[0].size = size;
        file
    });
    let other = &mut objects[1].sections[0];
    other.sectname = other.segname;
    let renames = [["__TEXT", "__TEXT", "__TEXT", "__text"].map(String::from)];
    let header = bald_macho_core::HeaderOptions { section_renames: &renames, ..Default::default() };
    bald_test_support_par::par(|par| {
        let plan =
            merge(par, Ordering::default(), &objects, (&Folds::default(), &[]), None, (false, &[]), &header).unwrap();
        assert_eq!(plan.output.len(), 1);
        assert_eq!(plan.output[0].sectname, "__text");
        let parts = [0, 1, 3].into_iter().enumerate().map(|(i, at)| (AtomId::from_indices_unchecked(i, 0), at));
        assert!(plan.output[0].parts.iter().copied().eq(parts));
    });
}

#[test]
fn filtering_preserves_order_and_keeps_folded_placements() {
    let mut objects = [1 << 30, 3, 7, 7].map(|size| {
        let mut file = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64);
        file.sections[0].size = size;
        file
    });
    let large = &mut objects[0].sections[0];
    large.sectname = large.segname;
    large.flags = bald_macho_types::S_ZEROFILL;
    let id = |file| AtomId::from_indices_unchecked(file, 0);
    let folds = Folds::from_iter([(id(2), id(3))]);
    let header = bald_macho_core::HeaderOptions::default();
    bald_test_support_par::par(|par| {
        for (order, text) in [(None, 0), (Some(&[][..]), 1)] {
            let plan = merge(
                par,
                Ordering { order_file: order, ..Default::default() },
                &objects,
                (&folds, &[]),
                None,
                (false, &[]),
                &header,
            )
            .unwrap();
            assert_eq!(plan.output.len(), 2);
            assert_eq!(plan.output[text].parts, [(id(1), 0), (id(3), 3)]);
            assert_eq!(plan.output[1 - text].parts, [(id(0), 0)]);
            let folded = plan.placements.get(id(2)).unwrap();
            assert_eq!((folded.out_sec.index(), folded.offset), (text, 3));
        }
    });
}

#[test]
fn only_bounded_names_that_an_atom_reaches_are_kept() {
    let objects = [MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64)];
    let header = bald_macho_core::HeaderOptions::default();
    let routing = bald_macho_section_renames::Routing::new(&header).unwrap();
    let made: Vec<String> = (0..40).map(|i| format!("__made{i}")).collect();
    let mut bounded: Vec<(&str, &str)> = made.iter().map(|name| ("__DATA", name.as_str())).collect();
    let few = &bounded[..3];
    assert_eq!(reached(few, objects[0].sections.iter(), false, &routing), few);
    bounded.extend([("__TEXT", "__text"); 2]);
    assert_eq!(reached(&bounded, objects[0].sections.iter(), false, &routing), [("__TEXT", "__text")]);
}
