//! Dense mixed-alignment pools, with one whole representative of each
//! distinct value. This profile does not infer a layout from references.
//! Require forced, disjoint locations and account separately for zero atoms.
use crate::Error;
use bald_validate_elf::Section;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Atom<'a> {
    data: &'a [u8],
    constant: bool,
}

impl<'a> Atom<'a> {
    fn constant(data: &'a [u8]) -> Self {
        // A zero-valued fixed constant can share one slot with an
        // equally wide empty string. Other representations stay distinct.
        Self { data, constant: data.iter().any(|&b| b != 0) }
    }
}

type Locations<'a> = BTreeMap<Atom<'a>, u64>;
type Occupied<'a> = BTreeMap<u64, Atom<'a>>;

fn locate_nonzero<'a>(requirements: &Locations<'a>, out: &Section<'_>, plain: u64) -> Result<Occupied<'a>, Error> {
    let mut pending = Vec::new();
    for (&atom, &alignment) in requirements {
        if atom.data.iter().all(|&b| b == 0) {
            continue;
        }
        let first = plain.checked_next_multiple_of(alignment).unwrap_or(out.size);
        let mut options = vec![];
        for offset in (first..out.size).step_by(alignment as usize) {
            if out.data[offset as usize..].starts_with(atom.data) {
                options.push(offset);
            }
        }
        if options.is_empty() {
            return Err(Error::Contradiction(format!("missing aligned {}-byte atom", atom.data.len())));
        }
        pending.push((atom, options));
    }

    // An aligned substring of a different (possibly wider) value cannot
    // simultaneously own storage. Do not choose among remaining alternatives.
    let mut occupied = Occupied::new();
    while !pending.is_empty() {
        let n = pending.len();
        for (atom, options) in std::mem::take(&mut pending) {
            let free = |&&start: &&u64| {
                let end = start + atom.data.len() as u64;
                occupied.range(..end).next_back().is_none_or(|(&at, other)| at + other.data.len() as u64 <= start)
            };
            let mut candidates = options.iter().filter(free);
            let Some(&offset) = candidates.next() else {
                return Err(Error::Unsupported("overlapping or suffix-shared mixed pool".into()));
            };
            if candidates.next().is_some() {
                pending.push((atom, options));
            } else {
                occupied.insert(offset, atom);
            }
        }
        if pending.len() == n {
            return Err(Error::Unsupported("ambiguous aligned atoms".into()));
        }
    }
    Ok(occupied)
}

fn locate<'a>(requirements: &Locations<'a>, out: &Section<'_>, plain: u64) -> Result<Locations<'a>, Error> {
    let occupied = locate_nonzero(requirements, out, plain)?;
    let alignments: BTreeSet<_> = requirements.values().copied().collect();
    let mut zeroes: Locations<'_> =
        requirements.iter().filter(|(k, _)| k.data.iter().all(|&b| b == 0)).map(|(&k, &v)| (k, v)).collect();
    let mut locations = Locations::new();
    let mut gaps = Vec::new();
    let mut cursor = plain;
    for (&at, &atom) in &occupied {
        locations.insert(atom, out.addr + at);
        // An aligned run may start on a stricter alignment than its first
        // string requires. Only allow alignments demanded by an actual atom.
        if !alignments.iter().any(|&a| cursor.checked_next_multiple_of(a) == Some(at)) {
            gaps.push((cursor, at));
        }
        if out.data[cursor as usize..at as usize].iter().any(|&b| b != 0) {
            return Err(Error::Contradiction(format!("unexplained mixed pool bytes at {cursor:#x}")));
        }
        cursor = at + atom.data.len() as u64;
    }
    if cursor < out.size {
        if out.data[cursor as usize..].iter().any(|&b| b != 0) {
            return Err(Error::Contradiction("unexplained mixed pool tail".into()));
        }
        gaps.push((cursor, out.size));
    }

    // Each gap that isn't pure padding needs at least one zero value.
    // Equal counts force exactly one per gap. Zero fill on either side
    // must stop at an observed alignment. No padding after the last atom.
    if gaps.len() > zeroes.len() {
        return Err(Error::Contradiction("excess padding in mixed pool".into()));
    }
    if gaps.len() != zeroes.len() {
        return Err(Error::Unsupported("zeroes hidden in mixed pool padding".into()));
    }
    while !gaps.is_empty() {
        let n = gaps.len();
        for (start, end) in std::mem::take(&mut gaps) {
            let mut options = BTreeSet::new();
            for &a in &alignments {
                let Some(at) = start.checked_next_multiple_of(a) else { continue };
                for (&atom, &alignment) in &zeroes {
                    if at.is_multiple_of(alignment)
                        && let Some(stop) = at.checked_add(atom.data.len() as u64)
                        && (stop == end
                            || end != out.size
                                && alignments.iter().any(|&b| stop.checked_next_multiple_of(b) == Some(end)))
                    {
                        options.insert((at, atom));
                    }
                }
            }
            if options.is_empty() {
                return Err(Error::Contradiction("unexplained zero atom gap".into()));
            }
            if options.len() == 1 {
                let (at, atom) = options.pop_first().unwrap();
                locations.insert(atom, out.addr + at);
                zeroes.remove(&atom);
            } else {
                gaps.push((start, end));
            }
        }
        if gaps.len() == n {
            return Err(Error::Unsupported("ambiguous zero atoms".into()));
        }
    }
    Ok(locations)
}

pub fn placements<'a>(
    strings: &BTreeMap<&'a [u8], u64>,
    constants: &mut crate::fixed::Fixed<'a>,
    out: &Section<'_>,
    plain: u64,
) -> Result<BTreeMap<&'a [u8], u64>, Error> {
    let mut required = Locations::new();
    for (&data, &align) in strings {
        required.insert(Atom { data, constant: false }, align);
    }
    for &data in constants.atoms.values().flat_map(|m| m.values()) {
        let width = data.len() as u64;
        if width > out.align {
            return Err(Error::Contradiction("misaligned mixed constant pool".into()));
        }
        let need = required.entry(Atom::constant(data)).or_default();
        *need = (*need).max(width);
    }
    let locations = locate(&required, out, plain)?;
    for &data in constants.atoms.values().flat_map(|m| m.values()) {
        constants.locations.insert(data, locations[&Atom::constant(data)]);
    }
    Ok(strings.keys().map(|&data| (data, locations[&Atom { data, constant: false }])).collect())
}
