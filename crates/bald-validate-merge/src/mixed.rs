//! Dense mixed-alignment pools, with one whole representative of each
//! distinct value. This profile does not infer a layout from references.
//! Require forced, disjoint locations and account separately for zero atoms.
use crate::Error;
use bald_validate_elf::{Elf, Section};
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

/// Different section alignments may require distinct copies of the
/// same bytes. An address into a different copy is not interchangeable.
#[derive(Default)]
pub struct Copies<'a> {
    pub alignments: BTreeMap<&'a [u8], BTreeSet<u64>>,
    pub lower: BTreeMap<(&'a [u8], u64), u64>,
    zero: BTreeMap<&'a [u8], u64>,
}

impl<'a> Copies<'a> {
    /// When a zero-filled constant is indistinguishable from normal
    /// alignment fill, a uniquely named object can propose its position.
    /// No instruction or other dependent field is read for this purpose.
    pub fn propose_zero(
        &mut self,
        objects: &[Elf<'a>],
        constants: &crate::fixed::Fixed<'a>,
        image: &Elf<'_>,
        output: usize,
    ) -> Result<(), Error> {
        for (&(file, section), atoms) in &constants.atoms {
            for s in &objects[file].symbols {
                if s.section != section || s.kind != 1 {
                    continue;
                }
                let Some(&data) = atoms.get(&s.value) else { continue };
                if data.len() as u64 != s.size || data.iter().any(|&b| b != 0) {
                    continue;
                }
                let mut candidates = image
                    .symbols
                    .iter()
                    .filter(|o| o.section == output && o.kind == 1 && o.size == s.size && o.name == s.name);
                let Some(found) = candidates.next() else { continue };
                if candidates.next().is_some() {
                    continue;
                }
                if self.zero.insert(data, found.value).is_some_and(|at| at != found.value) {
                    return Err(Error::Contradiction("inconsistent named zero constants".into()));
                }
            }
        }
        Ok(())
    }

    /// A named zero can own the tail of an otherwise valid zero-fill gap
    /// only when both the preceding and the following atoms agree with
    /// that placement. The normal gap solver handles all other constants.
    fn named_zeroes(
        &mut self,
        occupied: &mut Occupied<'a>,
        zeroes: &mut Locations<'a>,
        out: &Section<'_>,
        plain: u64,
        alignments: &BTreeSet<u64>,
    ) -> Result<(), Error> {
        for (&data, &va) in &self.zero {
            let atom = Atom::constant(data);
            let Some(&alignment) = zeroes.get(&atom) else { continue };
            let Some(at) = va.checked_sub(out.addr).filter(|&at| at >= plain && at < out.size) else {
                return Err(Error::Contradiction("zero object outside pool".into()));
            };
            if !at.is_multiple_of(data.len() as u64)
                || !out.data[at as usize..].starts_with(data)
                || !free(occupied, at, data)
            {
                return Err(Error::Contradiction("misaligned, overlapping or incorrect named zero object".into()));
            }
            // The input can contain an empty string identical to the
            // constant, but with a second, stronger alignment requirement.
            let low = data.len() as u64;
            let split = !at.is_multiple_of(alignment);
            if split && !self.alignments.get(data).is_some_and(|a| a.len() == 2 && a.contains(&low)) {
                return Err(Error::Unsupported("unknown split zero variant".into()));
            }
            let end = occupied.range(at..).next().map_or(out.size, |(&k, _)| k);
            let start = occupied.range(..at).next_back().map_or(plain, |(&k, v)| k + v.data.len() as u64);
            if start.checked_next_multiple_of(if split { low } else { alignment }) == Some(at)
                && at + data.len() as u64 == end
                && alignments.iter().any(|&n| start.checked_next_multiple_of(n) == Some(end))
            {
                occupied.insert(at, atom);
                if split {
                    self.lower.insert((data, low), va);
                } else {
                    zeroes.remove(&atom);
                }
            } else if split {
                return Err(Error::Unsupported("split zero outside natural alignment fill".into()));
            }
        }
        Ok(())
    }

    fn claim(&mut self, occupied: &mut Occupied<'a>, out: &Section<'_>, plain: u64) -> Result<(), Error> {
        for (&data, alignments) in self.alignments.iter().filter(|(_, align)| align.len() == 2) {
            let low = *alignments.first().unwrap();
            let high = *alignments.last().unwrap();
            if data.iter().all(|&b| b == 0) {
                continue;
            }
            let first = plain.checked_next_multiple_of(low).unwrap_or(out.size);
            let mut available = (first..out.size).step_by(low as usize).filter(|&at| {
                !at.is_multiple_of(high) && out.data[at as usize..].starts_with(data) && free(occupied, at, data)
            });
            let Some(start) = available.next() else { continue };
            if available.next().is_some() {
                return Err(Error::Unsupported("ambiguous lower-alignment copy".into()));
            }
            occupied.insert(start, Atom { data, constant: false });
            self.lower.insert((data, low), out.addr + start);
        }
        Ok(())
    }
}

fn free(occupied: &Occupied<'_>, start: u64, data: &[u8]) -> bool {
    let end = start + data.len() as u64;
    occupied.range(..end).next_back().is_none_or(|(&at, other)| at + other.data.len() as u64 <= start)
}

fn locate_nonzero<'a>(
    requirements: &Locations<'a>,
    copies: &mut Copies<'a>,
    out: &Section<'_>,
    plain: u64,
) -> Result<Occupied<'a>, Error> {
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
            let mut candidates = options.iter().filter(|&&start| free(&occupied, start, atom.data));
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
            // A shorter string can appear inside a second whole copy
            // of a longer one with weaker alignment.
            let before = occupied.len();
            copies.claim(&mut occupied, out, plain)?;
            if before == occupied.len() {
                return Err(Error::Unsupported("ambiguous aligned atoms".into()));
            }
        }
    }
    Ok(occupied)
}

fn locate<'a>(
    requirements: &Locations<'a>,
    copies: &mut Copies<'a>,
    out: &Section<'_>,
    plain: u64,
) -> Result<Locations<'a>, Error> {
    let mut occupied = locate_nonzero(requirements, copies, out, plain)?;
    copies.claim(&mut occupied, out, plain)?;
    let alignments: BTreeSet<_> = requirements.values().chain(copies.alignments.values().flatten()).copied().collect();
    let mut zeroes: Locations<'_> =
        requirements.iter().filter(|(k, _)| k.data.iter().all(|&b| b == 0)).map(|(&k, &v)| (k, v)).collect();
    copies.named_zeroes(&mut occupied, &mut zeroes, out, plain, &alignments)?;
    let mut locations = Locations::new();
    let mut gaps = Vec::new();
    let mut cursor = plain;
    for (&at, &atom) in &occupied {
        if at.is_multiple_of(requirements[&atom]) {
            locations.insert(atom, out.addr + at);
        }
        // An aligned run may start on a stricter alignment than its first
        // string requires. Only allow alignments demanded by an actual atom.
        if !alignments.iter().any(|&a| cursor.checked_next_multiple_of(a) == Some(at)) {
            gaps.push((cursor, at, requirements[&atom]));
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
        gaps.push((cursor, out.size, 1));
    }

    // Each gap that isn't pure padding needs at least one zero value.
    // Equal counts force exactly one per gap. Admit one block boundary,
    // before the zero or immediately after a zero that needs no leading
    // padding. Never add padding after the very last atom.
    if gaps.len() > zeroes.len() {
        return Err(Error::Contradiction("excess padding in mixed pool".into()));
    }
    if gaps.len() != zeroes.len() {
        return Err(Error::Unsupported("zeroes hidden in mixed pool padding".into()));
    }
    while !gaps.is_empty() {
        let n = gaps.len();
        for (start, end, next) in std::mem::take(&mut gaps) {
            let mut options = BTreeSet::new();
            for &a in &alignments {
                let Some(at) = start.checked_next_multiple_of(a) else { continue };
                for (&atom, &alignment) in &zeroes {
                    if at.is_multiple_of(alignment)
                        && let Some(stop) = at.checked_add(atom.data.len() as u64)
                        && (stop.checked_next_multiple_of(next) == Some(end)
                            || at == start
                                && end != out.size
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
                gaps.push((start, end, next));
            }
        }
        if gaps.len() == n {
            return Err(Error::Unsupported("ambiguous zero atoms".into()));
        }
    }
    Ok(locations)
}

pub fn placements<'a>(
    copies: &mut Copies<'a>,
    constants: &mut crate::fixed::Fixed<'a>,
    out: &Section<'_>,
    plain: u64,
) -> Result<BTreeMap<&'a [u8], u64>, Error> {
    let mut required = Locations::new();
    for (&data, align) in &copies.alignments {
        required.insert(Atom { data, constant: false }, *align.last().unwrap());
    }
    for &data in constants.atoms.values().flat_map(|m| m.values()) {
        let width = data.len() as u64;
        if width > out.align {
            return Err(Error::Contradiction("misaligned mixed constant pool".into()));
        }
        let need = required.entry(Atom::constant(data)).or_default();
        *need = (*need).max(width);
    }
    let locations = locate(&required, copies, out, plain)?;
    for &data in constants.atoms.values().flat_map(|m| m.values()) {
        constants.locations.insert(data, locations[&Atom::constant(data)]);
    }
    Ok(copies.alignments.keys().map(|&data| (data, locations[&Atom { data, constant: false }])).collect())
}
