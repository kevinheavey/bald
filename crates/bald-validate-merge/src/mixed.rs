//! Dense mixed-alignment pools, with one whole representative of each
//! distinct value. This profile does not infer a layout from references.
//! Require forced, disjoint locations and account separately for zero atoms.
use crate::{Error, SectionId};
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
type Origin = (usize, usize, u64);
type Occupied<'a> = BTreeMap<u64, Atom<'a>>;

/// Different section alignments may require distinct copies of the
/// same bytes. An address into a different copy is not interchangeable.
#[derive(Default)]
pub struct Copies<'a> {
    origins: BTreeMap<Atom<'a>, BTreeMap<u64, Origin>>,
    lower: BTreeMap<(Atom<'a>, u64), u64>,
    zero: BTreeMap<&'a [u8], u64>,
}

impl<'a> Copies<'a> {
    fn record(&mut self, atom: Atom<'a>, align: u64, id: SectionId, start: u64) {
        let key = (id.0, id.1, start);
        let first = self.origins.entry(atom).or_default().entry(align).or_insert(key);
        *first = (*first).min(key);
    }

    fn origin(&self, atom: Atom<'_>, at: u64) -> Origin {
        let variants = &self.origins[&atom];
        let low = *variants.keys().next().unwrap();
        if self.lower.contains_key(&(atom, low)) {
            let high = *variants.keys().next_back().unwrap();
            variants[&if at.is_multiple_of(high) { high } else { low }]
        } else {
            *variants.values().min().unwrap()
        }
    }

    pub fn record_string(&mut self, data: &'a [u8], align: u64, id: SectionId, start: u64) {
        self.record(Atom { data, constant: false }, align, id, start);
    }

    pub fn lower(&self, data: &[u8], s: &Section<'_>) -> Option<u64> {
        let atom = if s.flags & 32 == 0 { Atom::constant(data) } else { Atom { data, constant: false } };
        self.lower.get(&(atom, s.align.max(1))).copied()
    }

    /// When a zero-filled constant is indistinguishable from normal
    /// alignment fill, a uniquely named object can propose its position.
    /// No instruction or other dependent field is read for this purpose.
    pub fn collect_constants(
        &mut self,
        objects: &[Elf<'a>],
        constants: &crate::fixed::Fixed<'a>,
        image: &Elf<'_>,
        output: usize,
    ) -> Result<(), Error> {
        for (&(file, section), atoms) in &constants.atoms {
            let align = objects[file].sections[section].align;
            for (&offset, &data) in atoms {
                self.record(Atom::constant(data), align, (file, section), offset);
            }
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
            let low = *self.origins[&atom].keys().next().unwrap();
            if !at.is_multiple_of(low) || !out.data[at as usize..].starts_with(data) || !free(occupied, at, data) {
                return Err(Error::Contradiction("misaligned, overlapping or incorrect named zero object".into()));
            }
            // The input can contain an empty string identical to the
            // constant, but with a second, stronger alignment requirement.
            let split = !at.is_multiple_of(alignment);
            if split && self.origins[&atom].len() != 2 {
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
                    self.lower.insert((atom, low), va);
                } else {
                    zeroes.remove(&atom);
                }
            } else if split {
                return Err(Error::Unsupported("split zero outside natural alignment fill".into()));
            }
        }
        Ok(())
    }

    fn claim(&mut self, occupied: &mut Occupied<'a>, index: &Index<'_>) -> Result<(), Error> {
        for (&atom, alignments) in self.origins.iter().filter(|(_, align)| align.len() == 2) {
            let data = atom.data;
            let low = *alignments.keys().next().unwrap();
            let high = *alignments.keys().next_back().unwrap();
            if data.iter().all(|&b| b == 0) {
                continue;
            }
            let mut available =
                index.find(data, low).filter(|&at| !at.is_multiple_of(high) && free(occupied, at, data));
            let Some(mut start) = available.next() else { continue };
            if let Some(other) = available.next() {
                // A fixed-width value can be the prefix of a required
                // string. Only distinguish two such slots when both
                // neighbours bracket exactly one copy in input order.
                let origin = alignments[&low];
                let ordered = |&at: &u64| {
                    let Some((&p, &prev)) = occupied.range(..at).next_back() else {
                        return false;
                    };
                    let Some((&n, &next)) = occupied.range(at..).next() else {
                        return false;
                    };
                    p + prev.data.len() as u64 == at && self.origin(prev, p) < origin && origin < self.origin(next, n)
                };
                let sites = [start, other];
                let mut matching = sites.into_iter().filter(ordered);
                if !atom.constant
                    || available.next().is_some()
                    || self.lower.contains_key(&(atom, low))
                    || matching.clone().count() != 1
                {
                    return Err(Error::Unsupported("ambiguous lower-alignment copy".into()));
                }
                start = matching.next().unwrap();
            }
            occupied.insert(start, atom);
            self.lower.insert((atom, low), index.addr + start);
        }
        Ok(())
    }
}

fn free(occupied: &Occupied<'_>, start: u64, data: &[u8]) -> bool {
    let end = start + data.len() as u64;
    occupied.range(..end).next_back().is_none_or(|(&at, other)| at + other.data.len() as u64 <= start)
}

// Two integer constants can differ only by a zero extension. Inside
// a run, the next independently owned value fixes the end modulo its
// own alignment. Require a unique assignment of both disjoint slots.
fn assign_prefix_pair<'a>(
    pending: &[(Atom<'a>, Vec<u64>)],
    occupied: &mut Occupied<'a>,
    requirements: &Locations<'a>,
    copies: &Copies<'a>,
) -> bool {
    let [(small, first), (large, second)] = pending else {
        return false;
    };
    if !small.constant
        || !large.constant
        || !large.data.strip_prefix(small.data).is_some_and(|tail| !tail.is_empty() && tail.iter().all(|&b| b == 0))
    {
        return false;
    }
    let slots = |atom: Atom<'a>, positions: &[u64]| {
        positions.iter().copied().filter(|&p| free(occupied, p, atom.data)).collect::<Vec<_>>()
    };
    let candidates = slots(*small, first);
    let [a, b] = candidates.as_slice() else {
        return false;
    };
    if candidates != slots(*large, second) || b - a < large.data.len() as u64 {
        return false;
    }
    let fits = |at, atom: Atom<'a>| {
        let Some((&end, &next)) = occupied.range(at..).next() else {
            return false;
        };
        let align = requirements[&next];
        copies.origin(atom, at) < copies.origin(next, end)
            && end.is_multiple_of(align)
            && (at + atom.data.len() as u64).checked_next_multiple_of(align) == Some(end)
    };
    let (a, b) = match (fits(*a, *small) && fits(*b, *large), fits(*b, *small) && fits(*a, *large)) {
        (true, false) => (*a, *b),
        (false, true) => (*b, *a),
        _ => return false,
    };
    occupied.insert(a, *small);
    occupied.insert(b, *large);
    true
}

// Every nonzero atom has at least two bytes. Index adjacent pairs once,
// then try the least frequent pair in each atom. The index only narrows
// the search. Check every candidate's complete bytes and alignment.
struct Index<'a> {
    addr: u64,
    plain: u64,
    bytes: &'a [u8],
    pairs: Vec<Vec<u64>>,
}

fn pair(data: &[u8]) -> usize {
    usize::from(u16::from_le_bytes([data[0], data[1]]))
}

impl<'a> Index<'a> {
    fn new(out: &Section<'a>, plain: u64) -> Self {
        let mut pairs = vec![Vec::new(); 1 << 16];
        for (offset, bytes) in out.data.windows(2).enumerate().skip(plain as usize) {
            pairs[pair(bytes)].push(offset as u64);
        }
        Self { addr: out.addr, bytes: out.data, plain, pairs }
    }

    fn find<'b>(&'b self, data: &'b [u8], align: u64) -> impl Iterator<Item = u64> + 'b {
        let (prefix, sites) =
            data.windows(2).map(|p| &self.pairs[pair(p)]).enumerate().min_by_key(|(_, s)| s.len()).unwrap();
        sites.iter().filter_map(move |pos| pos.checked_sub(prefix as u64)).filter(move |&at| {
            at >= self.plain && at.is_multiple_of(align) && self.bytes[at as usize..].starts_with(data)
        })
    }
}

fn locate_nonzero<'a>(
    requirements: &Locations<'a>,
    copies: &mut Copies<'a>,
    index: &Index<'_>,
) -> Result<Occupied<'a>, Error> {
    let mut pending = Vec::new();
    for (&atom, &alignment) in requirements {
        if atom.data.iter().all(|&b| b == 0) {
            continue;
        }
        let options: Vec<_> = index.find(atom.data, alignment).collect();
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
            copies.claim(&mut occupied, index)?;
            if before == occupied.len() {
                if assign_prefix_pair(&pending, &mut occupied, requirements, copies) {
                    break;
                }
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
    let index = &Index::new(out, plain);
    let mut occupied = locate_nonzero(requirements, copies, index)?;
    copies.claim(&mut occupied, index)?;
    let alignments: BTreeSet<_> =
        requirements.values().chain(copies.origins.values().flat_map(|m| m.keys())).copied().collect();
    let mut zeroes: Locations<'_> =
        requirements.iter().filter(|(k, _)| k.data.iter().all(|&b| b == 0)).map(|(&k, &v)| (k, v)).collect();
    copies.named_zeroes(&mut occupied, &mut zeroes, out, plain, &alignments)?;
    let mut locations = Locations::new();
    let mut gaps = Vec::new();
    let mut cursor = plain;
    let mut previous = None;
    let mut interior = Vec::new();
    for (&at, &atom) in &occupied {
        if at.is_multiple_of(requirements[&atom]) {
            locations.insert(atom, out.addr + at);
        }
        // An aligned run may start on a stricter alignment than its first
        // string requires. Only allow alignments demanded by an actual atom.
        let next = if at.is_multiple_of(requirements[&atom]) {
            requirements[&atom]
        } else {
            *copies.origins[&atom].keys().next().unwrap()
        };
        if !alignments.iter().any(|&a| cursor.checked_next_multiple_of(a) == Some(at)) {
            gaps.push((cursor, at, next));
        } else if cursor.checked_next_multiple_of(next) != Some(at)
            && let Some(prev) = previous
        {
            // Within a run in input order, a zero constant can
            // fill a gap too long for the next atom's own alignment. Only
            // admit an exact fit between its two ordered neighbours.
            for (&z, &align) in &zeroes {
                let origin = *copies.origins[&z].values().min().unwrap();
                if prev < origin
                    && origin < copies.origin(atom, at)
                    && let Some(start) = cursor.checked_next_multiple_of(align)
                    && start.checked_add(z.data.len() as u64) == Some(at)
                {
                    interior.push((at, start, z));
                }
            }
        }
        previous = Some(copies.origin(atom, at));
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
    if gaps.len() + interior.len() == zeroes.len() {
        let mut last = None;
        for (end, at, atom) in interior {
            if Some(end) == last || zeroes.remove(&atom).is_none() {
                return Err(Error::Unsupported("ambiguous ordered zero atom".into()));
            }
            last = Some(end);
            locations.insert(atom, out.addr + at);
        }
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
    aligned_empty: &BTreeSet<&[u8]>,
) -> Result<BTreeMap<&'a [u8], u64>, Error> {
    let mut required = Locations::new();
    for (&atom, align) in &copies.origins {
        if atom.data.iter().all(|&b| b == 0) && !aligned_empty.contains(atom.data) && !constants.contains(atom.data) {
            continue;
        }
        let high = *align.keys().next_back().unwrap();
        if high > out.align {
            return Err(Error::Contradiction("misaligned mixed constant pool".into()));
        }
        required.insert(atom, high);
    }
    let locations = locate(&required, copies, out, plain)?;
    for &data in constants.atoms.values().flat_map(|m| m.values()) {
        constants.locations.insert(data, locations[&Atom::constant(data)]);
    }
    Ok(locations
        .into_iter()
        .filter(|(atom, _)| !atom.constant && (atom.data.iter().any(|&b| b != 0) || aligned_empty.contains(atom.data)))
        .map(|(atom, va)| (atom.data, va))
        .collect())
}
