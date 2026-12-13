//! Dense mixed-alignment pools, with one whole representative of each
//! distinct value. This profile does not infer a layout from references.
//! Require forced, disjoint locations and account separately for zero atoms.
#![forbid(unsafe_code)]
use bald_validate_elf::Section;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

type SectionId = (usize, usize);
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
    locations: Locations<'a>,
}

impl<'a> Copies<'a> {
    fn record(&mut self, atom: Atom<'a>, align: u64, id: SectionId, start: u64) {
        let key = (id.0, id.1, start);
        let first = self.origins.entry(atom).or_default().entry(align).or_insert(key);
        *first = (*first).min(key);
    }

    // Each distinct placement witnesses one or more requested alignments.
    // Label it with the strongest one it can satisfy. Two placements
    // with the same label would leave at least one ambiguous use.
    fn class(&self, atom: Atom<'_>, at: u64) -> u64 {
        *self.origins[&atom].keys().rev().find(|&&n| at.is_multiple_of(n)).unwrap()
    }

    fn origin(&self, atom: Atom<'_>, at: u64) -> Origin {
        let variants = &self.origins[&atom];
        let class = self.class(atom, at);
        let mut first = variants[&class];
        for (&align, &origin) in variants.range(..class).rev() {
            if self.lower.contains_key(&(atom, align)) {
                break;
            }
            first = first.min(origin);
        }
        first
    }

    pub fn record_string(&mut self, data: &'a [u8], align: u64, id: SectionId, start: u64) {
        self.record(Atom { data, constant: false }, align, id, start);
    }

    pub fn address(&self, data: &[u8], s: &Section<'_>) -> Option<u64> {
        let atom = if s.flags & 32 == 0 { Atom::constant(data) } else { Atom { data, constant: false } };
        let align = s.align.max(1);
        self.origins.get(&atom)?.get(&align)?;
        // The weakest compatible copy accounts for this alignment.
        self.lower
            .range((atom, align)..=(atom, u64::MAX))
            .next()
            .map(|(_, va)| va)
            .or_else(|| self.locations.get(&atom))
            .copied()
    }

    pub fn record_constant(&mut self, data: &'a [u8], align: u64, id: SectionId, start: u64) {
        self.record(Atom::constant(data), align, id, start);
    }

    pub fn propose_zero(&mut self, data: &'a [u8], va: u64) -> Result<(), Error> {
        if self.zero.insert(data, va).is_some_and(|at| at != va) {
            return Err(Error::Contradiction("inconsistent named zero constants".into()));
        }
        Ok(())
    }

    pub fn drop_padding(&mut self, aligned_empty: &BTreeSet<&[u8]>) {
        self.origins.retain(|atom, _| atom.data.iter().any(|&b| b != 0) || aligned_empty.contains(atom.data));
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

    fn ordered(&self, occupied: &Occupied<'_>, at: u64, atom: Atom<'_>) -> Option<u64> {
        let (&before, &prev) = occupied.range(..at).next_back()?;
        let (&after, &next) = occupied.range(at..).next()?;
        let start = before + prev.data.len() as u64;
        let end = at + atom.data.len() as u64;
        let origin = self.origin(atom, at);
        (self.origin(prev, before) < origin
            && origin < self.origin(next, after)
            && start.checked_next_multiple_of(self.class(atom, at)) == Some(at)
            && end.checked_next_multiple_of(self.class(next, after)) == Some(after))
        .then_some(after)
    }

    // Every nonzero output byte needs a disjoint input owner, even
    // when the same value also occurs at a stronger alignment. Keep
    // the actual low-alignment slots distinct from embedded substrings.
    fn claim(
        &mut self,
        occupied: &mut Occupied<'a>,
        index: &Index<'_>,
        pending: &[(Atom<'a>, Vec<u64>)],
    ) -> Result<(), Error> {
        let mut missing = BTreeSet::new();
        let mut sites = BTreeMap::<_, Vec<_>>::new();
        for (atom, positions) in pending {
            let slot = (*atom, *self.origins[atom].keys().next_back().unwrap());
            missing.insert(slot);
            sites.insert(slot, positions.clone());
        }
        for (&atom, variants) in &self.origins {
            if variants.len() < 2 || atom.data.iter().all(|&b| b == 0) {
                continue;
            }
            let low = *variants.keys().next().unwrap();
            let high = *variants.keys().next_back().unwrap();
            for at in index.find(atom.data, low).filter(|at| !at.is_multiple_of(high)) {
                sites.entry((atom, self.class(atom, at))).or_default().push(at);
            }
        }

        loop {
            let mut forced = BTreeSet::new();
            let mut owners = BTreeMap::new();
            for (&slot, positions) in &mut sites {
                let (atom, _) = slot;
                positions.retain(|&at| free(occupied, at, atom.data));
                if missing.contains(&slot)
                    && let [at] = positions.as_slice()
                {
                    forced.insert((*at, slot));
                }
                for &at in positions.iter() {
                    for (i, &byte) in atom.data.iter().enumerate() {
                        if byte != 0 {
                            owners.entry(at + i as u64).and_modify(|owner| *owner = None).or_insert(Some((at, slot)));
                        }
                    }
                }
            }
            forced.extend(owners.into_values().flatten());
            if forced.is_empty() {
                // Within an ordered run the nearest two independent
                // neighbours can uniquely bracket a whole spelling.
                let mut ordered = BTreeMap::new();
                for (&slot, positions) in &sites {
                    for &at in positions {
                        if let Some(end) = self.ordered(occupied, at, slot.0) {
                            ordered.entry(end).and_modify(|owner| *owner = None).or_insert(Some((at, slot)));
                        }
                    }
                }
                forced.extend(ordered.into_values().flatten());
            }
            if forced.is_empty() {
                if missing.is_empty() && sites.values().all(Vec::is_empty) {
                    return Ok(());
                }
                return Err(Error::Unsupported("ambiguous aligned atoms".into()));
            }
            for (at, slot) in forced {
                let (atom, align) = slot;
                if sites.remove(&slot).is_none() || !free(occupied, at, atom.data) {
                    return Err(Error::Unsupported("conflicting aligned atom witnesses".into()));
                }
                occupied.insert(at, atom);
                if !missing.remove(&slot) {
                    self.lower.insert((atom, align), index.addr + at);
                }
            }
        }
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
            if assign_prefix_pair(&pending, &mut occupied, requirements, copies) {
                pending.clear();
            }
            break;
        }
    }
    copies.claim(&mut occupied, index, &pending)?;
    Ok(occupied)
}

// Permit one run boundary before the zero, or immediately after a
// zero needing no leading padding. No trailing fill after the final atom.
fn zero_options<'a>(
    (start, end, next): (u64, u64, u64),
    zeroes: &Locations<'a>,
    alignments: &BTreeSet<u64>,
    size: u64,
) -> BTreeSet<(u64, Atom<'a>)> {
    let mut options = BTreeSet::new();
    for &a in alignments {
        let Some(at) = start.checked_next_multiple_of(a) else { continue };
        for (&atom, &alignment) in zeroes {
            if at.is_multiple_of(alignment)
                && let Some(stop) = at.checked_add(atom.data.len() as u64)
                && (stop.checked_next_multiple_of(next) == Some(end)
                    || at == start
                        && end != size
                        && alignments.iter().any(|&b| stop.checked_next_multiple_of(b) == Some(end)))
            {
                options.insert((at, atom));
            }
        }
    }
    options
}

// A boundary may include extra fill for a later member of the
// following run. Bound that alignment by observed atoms and by the
// zero atoms which could still fit in a gap in this same run.
fn run_alignment(copies: &Copies<'_>, occupied: &Occupied<'_>, zeroes: &Locations<'_>, start: u64) -> u64 {
    let mut previous = None;
    let mut end = start;
    let mut alignment = 1;
    for (&at, &atom) in occupied.range(start..) {
        let rank = copies.origin(atom, at);
        if previous.is_some_and(|p| p >= rank) {
            break;
        }
        let gap = at - end;
        for (&z, &align) in zeroes {
            if gap >= z.data.len() as u64 {
                alignment = alignment.max(align);
            }
        }
        alignment = alignment.max(copies.class(atom, at));
        previous = Some(rank);
        end = at + atom.data.len() as u64;
    }
    alignment
}

fn locate<'a>(
    requirements: &Locations<'a>,
    copies: &mut Copies<'a>,
    out: &Section<'_>,
    plain: u64,
) -> Result<Locations<'a>, Error> {
    let index = &Index::new(out, plain);
    let mut occupied = locate_nonzero(requirements, copies, index)?;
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
        let next = copies.class(atom, at);
        if !alignments.iter().any(|&a| cursor.checked_next_multiple_of(a) == Some(at)) {
            gaps.push((cursor, at, next));
        } else if cursor.checked_next_multiple_of(next) != Some(at)
            && let Some(prev) = previous
        {
            let rank = copies.origin(atom, at);
            // If even the maximum alignment of the run cannot explain
            // this gap, allow a zero that starts that run and fills the
            // gap exactly. Never infer a slot from an outbound pointer.
            let boundary = prev > rank
                && cursor.checked_next_multiple_of(run_alignment(copies, &occupied, &zeroes, at)) != Some(at);
            // Within a run in input order, a zero constant can
            // fill a gap too long for the next atom's own alignment. Only
            // admit an exact fit between its two ordered neighbours.
            for (&z, &align) in &zeroes {
                let origin = *copies.origins[&z].values().min().unwrap();
                if origin < rank
                    && let Some(start) = cursor.checked_next_multiple_of(align)
                    && (prev < origin || boundary && start == cursor)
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

    // A lower-alignment copy can be forced by an extra gap. Admit
    // only a unique exact fill where no primary slot could fit.
    if gaps.len() > zeroes.len() {
        let minima = zeroes.keys().map(|&z| (z, *copies.origins[&z].keys().next().unwrap())).collect();
        for gap in std::mem::take(&mut gaps) {
            let options = zero_options(gap, &minima, &alignments, out.size);
            if options.len() == 1
                && let Some(&(at, atom)) = options.first()
                && at == gap.0
                && gap.1 - at == atom.data.len() as u64
                && !at.is_multiple_of(zeroes[&atom])
            {
                let key = (atom, copies.class(atom, at));
                if copies.lower.insert(key, out.addr + at).is_some() {
                    return Err(Error::Unsupported("duplicate lower zero placement".into()));
                }
            } else {
                gaps.push(gap);
            }
        }
    }
    // Equal counts force exactly one zero value per remaining gap.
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
            let mut options = zero_options((start, end, next), &zeroes, &alignments, out.size);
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

impl Copies<'_> {
    /// Prove disjoint aligned witnesses for the tail after ordinary bytes.
    pub fn check(&mut self, out: &Section<'_>, plain: u64) -> Result<(), Error> {
        if out.size != out.data.len() as u64 || out.addr.checked_add(out.size).is_none() || plain >= out.size {
            return Err(Error::Contradiction("mixed pool extent".into()));
        }
        self.lower.clear();
        self.locations.clear();
        let mut required = Locations::new();
        for (&atom, align) in &self.origins {
            if atom.data.is_empty()
                || atom.data.len() == 1 && atom.data != [0]
                || align.keys().any(|a| !a.is_power_of_two())
            {
                return Err(Error::Unsupported("mixed atom format".into()));
            }
            let high = *align.keys().next_back().unwrap();
            if high > out.align || !out.addr.is_multiple_of(high) {
                return Err(Error::Contradiction("misaligned mixed constant pool".into()));
            }
            required.insert(atom, high);
        }
        self.locations = locate(&required, self, out, plain)?;
        Ok(())
    }
}
