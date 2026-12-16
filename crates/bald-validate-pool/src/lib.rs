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
        // equally wide empty string. The unordered solver keeps other
        // representations distinct.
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
        let primary = self.locations.get(&atom)?;
        self.origins.get(&atom)?.get(&align)?;
        // The weakest compatible copy accounts for this alignment.
        self.lower.range((atom, align)..=(atom, u64::MAX)).next().map(|(_, va)| va).or(Some(primary)).copied()
    }

    /// A later natural-alignment input may reuse either verified copy
    /// once an over-aligned section has forced a second representative.
    pub fn stronger_constant(&self, data: &[u8], id: SectionId) -> Option<u64> {
        let atom = Atom::constant(data);
        let (&high, &(file, section, _)) = self.origins.get(&atom)?.last_key_value()?;
        if !atom.constant || high <= data.len() as u64 || id <= (file, section) {
            return None;
        }
        self.locations.get(&atom).copied()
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

    fn ordered(&self, occupied: &Occupied<'_>, bytes: &[u8], at: u64, atom: Atom<'_>) -> Option<u64> {
        let (&before, &prev) = occupied.range(..at).next_back()?;
        let (&after, &next) = occupied.range(at..).next()?;
        let start = before + prev.data.len() as u64;
        let end = at + atom.data.len() as u64;
        let origin = self.origin(atom, at);
        (self.origin(prev, before) < origin
            && origin < self.origin(next, after)
            && start.checked_next_multiple_of(self.class(atom, at)) == Some(at)
            && end.checked_next_multiple_of(self.class(next, after)) == Some(after)
            // Both spellings can reach the same aligned neighbour, but
            // alignment cannot explain a nonzero suffix of a longer one.
            && bytes[start as usize..at as usize].iter().all(|&v| v == 0)
            && bytes[end as usize..after as usize].iter().all(|&v| v == 0))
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
            let mut ranges = Vec::new();
            for (&slot, positions) in &mut sites {
                let (atom, _) = slot;
                positions.retain(|&at| free(occupied, at, atom.data));
                if missing.contains(&slot)
                    && let [at] = positions.as_slice()
                {
                    forced.insert((*at, slot));
                }
                ranges.extend(positions.iter().map(|&at| (at, slot)));
            }
            // Visit every exclusive byte, even the tail of a long
            // candidate after the end of one nested inside it.
            ranges.sort_unstable_by_key(|&(at, _)| at);
            let mut sweep = Sweep::default();
            for (i, &(at, slot)) in ranges.iter().enumerate() {
                let next = ranges.get(i + 1).map_or(u64::MAX, |&(n, _)| n);
                let span = sweep.advance(i, at, at + slot.0.data.len() as u64, next);
                if !span.is_empty() && index.bytes[span.start as usize..span.end as usize].iter().any(|&b| b != 0) {
                    forced.insert(ranges[sweep.owner]);
                }
            }
            if forced.is_empty() {
                // Within an ordered run the nearest two independent
                // neighbours can uniquely bracket a whole spelling.
                let mut ordered = BTreeMap::new();
                for (&slot, positions) in &sites {
                    for &at in positions {
                        if let Some(end) = self.ordered(occupied, index.bytes, at, slot.0) {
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

// Candidates arrive by start position. Until the next start, one
// candidate alone covers exactly the bytes from the second-furthest
// end to the furthest end. Equal ends give an empty exclusive span.
#[derive(Default)]
struct Sweep {
    owner: usize,
    furthest: u64,
    second: u64,
}

impl Sweep {
    fn advance(&mut self, site: usize, start: u64, end: u64, next: u64) -> std::ops::Range<u64> {
        if end > self.furthest {
            self.second = self.furthest;
            self.furthest = end;
            self.owner = site;
        } else {
            self.second = self.second.max(end);
        }
        start.max(self.second)..next.min(self.furthest)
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
        // Small pools do not need a full 65,536-entry table.
        let count = (out.size - plain).min(1 << 16).next_power_of_two() as usize;
        let mut pairs = vec![Vec::new(); count];
        for (offset, bytes) in out.data.windows(2).enumerate().skip(plain as usize) {
            pairs[pair(bytes) & (count - 1)].push(offset as u64);
        }
        Self { addr: out.addr, bytes: out.data, plain, pairs }
    }

    fn find<'b>(&'b self, data: &'b [u8], align: u64) -> impl Iterator<Item = u64> + 'b {
        let (prefix, sites) = data
            .windows(2)
            .map(|p| &self.pairs[pair(p) & (self.pairs.len() - 1)])
            .enumerate()
            .min_by_key(|(_, s)| s.len())
            .unwrap();
        sites
            .iter()
            .filter_map(move |&pos| candidate(pos, prefix as u64, self.plain, align))
            .filter(move |&at| self.bytes[at as usize..].starts_with(data))
    }
}

fn candidate(position: u64, prefix: u64, plain: u64, alignment: u64) -> Option<u64> {
    position.checked_sub(prefix).filter(|&at| at >= plain && at.is_multiple_of(alignment))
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

// Within one ordered run a byte-aligned empty string can be followed
// by an independently aligned copy in the very same gap. The outside
// neighbours must bracket both input origins in strict order. Across a
// run boundary the leading bytes instead count as alignment fill.
fn ordered_empty(copies: &Copies<'_>, occupied: &Occupied<'_>, start: u64, high: u64) -> bool {
    let empty = Atom { data: &[0], constant: false };
    let classes = &copies.origins[&empty];
    let Some((&before, &left)) = occupied.range(..start).next_back() else { return false };
    let Some(&right) = occupied.get(&(high + 1)) else { return false };
    let (&alignment, &second) = classes.last_key_value().unwrap();
    let Some(&first) = classes.get(&1) else { return false };
    classes.len() == 2
        && start < high
        && start.checked_next_multiple_of(alignment) == Some(high)
        && copies.origin(left, before) < first
        && first < second
        && second < copies.origin(right, high + 1)
}

// A narrow witness for otherwise indistinguishable zeroes in padding.
// The 32-way pool profile orders runs by bits 32..=36 of the FxHash
// of each complete atom (including a string's terminator). This external
// digest only identifies a class, never equality or an address. Require
// exact bytes and check the order on all independently located atoms
// before admitting a slot. No relocated field participates in this check.
fn group(atom: Atom<'_>) -> usize {
    use std::hash::Hasher;
    let mut hash = rustc_hash::FxHasher::default();
    hash.write(atom.data);
    (hash.finish() >> 32) as usize & 31
}

fn ordered_padding<'a>(
    copies: &mut Copies<'a>,
    occupied: &Occupied<'a>,
    zeroes: &Locations<'a>,
    plain: u64,
    out: &Section<'_>,
) -> Option<Locations<'a>> {
    // Account for every copy here or leave this to the named/gap witnesses.
    if !copies.zero.is_empty() || copies.lower.keys().any(|(atom, _)| zeroes.contains_key(atom)) {
        return None;
    }
    let rows: Vec<_> = occupied.iter().map(|(&at, &atom)| (at, atom, (group(atom), copies.origin(atom, at)))).collect();
    // Require the entire sequence to be strictly ordered and the smaller
    // (16-class) ordering to be ruled out by the observed nonzero atoms.
    if rows.windows(2).any(|w| w[0].2 >= w[1].2) || rows.iter().map(|&(_, _, (g, _))| g % 16).is_sorted() {
        return None;
    }
    // The first member of a class starts at the maximum alignment
    // requested anywhere in that class. This includes zeroes even when
    // the next independently located atom has stricter alignment.
    let mut maxima = [1; 32];
    for (&atom, variants) in &copies.origins {
        let g = group(atom);
        maxima[g] = maxima[g].max(*variants.keys().next_back()?);
    }
    // Merge the first requests for zeroes into the independently
    // ordered neighbours. A single gap can contain several copies of
    // a zero, each forced by a later, stronger alignment.
    let mut pending = Vec::new();
    for &z in zeroes.keys() {
        for (&align, &origin) in &copies.origins[&z] {
            pending.push(((group(z), origin), z, align));
        }
    }
    pending.sort_unstable();
    let mut pending = pending.into_iter().peekable();
    let mut satisfied = Locations::new();
    let mut result = Locations::new();
    let mut lower = BTreeMap::new();
    let mut previous = None;
    let mut cursor = plain;
    for (at, atom, key @ (g, origin)) in rows {
        while let Some(((group, _), z, required)) = pending.next_if(|&(k, _, _)| k < key) {
            if required <= satisfied.get(&z).copied().unwrap_or(0) {
                continue;
            }
            // Require two independently located neighbours. A class
            // boundary can precede the zero but cannot follow it.
            if previous.is_none() || group != g {
                return None;
            }
            let align = if previous == Some(g) { required } else { maxima[g] };
            let start = cursor.checked_next_multiple_of(align)?;
            cursor = start.checked_add(z.data.len() as u64)?;
            let class = copies.class(z, start);
            satisfied.insert(z, class);
            if class == zeroes[&z] {
                result.insert(z, start);
            } else {
                lower.insert((z, class), out.addr.checked_add(start)?);
            }
            previous = Some(g);
        }
        let align = if previous == Some(g) {
            *copies.origins[&atom].iter().find(|(_, start)| **start == origin)?.0
        } else {
            maxima[g]
        };
        if cursor.checked_next_multiple_of(align)? != at {
            return None;
        }
        previous = Some(g);
        cursor = at.checked_add(atom.data.len() as u64)?;
    }
    if cursor != out.size || result.len() != zeroes.len() {
        return None;
    }
    copies.lower.extend(lower);
    Some(result)
}

fn locate<'a>(
    requirements: &Locations<'a>,
    copies: &mut Copies<'a>,
    out: &Section<'_>,
    plain: u64,
    ordered_only: bool,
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

    if !zeroes.is_empty()
        && let Some(slots) = ordered_padding(copies, &occupied, &zeroes, plain, out)
    {
        locations.extend(slots.into_iter().map(|(atom, at)| (atom, out.addr + at)));
        return Ok(locations);
    }
    if ordered_only {
        return Err(Error::Unsupported("no complete class order".into()));
    }
    // A lower-alignment copy can be forced by an extra gap. Admit
    // only a unique exact fill where no primary slot could fit.
    // Include pending interior witnesses in this count. Otherwise a
    // primary inside run padding can hide an obligatory extra copy.
    if gaps.len() + interior.len() > zeroes.len() {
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
    // A second copy may also have natural padding on either side. Its
    // input must occur between its two neighbours, in the same run.
    // Only accept the unique possible split, never read a user of it.
    if gaps.len() + interior.len() == zeroes.len() + 1 {
        let mut splits = Vec::new();
        for (i, &(start, end, next)) in gaps.iter().enumerate() {
            let Some((&prev, &left)) = occupied.range(..start).next_back() else { continue };
            let Some(&right) = occupied.get(&end) else { continue };
            for (&atom, &high) in &zeroes {
                let variants = &copies.origins[&atom];
                let (&low, &origin) = variants.first_key_value().unwrap();
                let Some(at) = start.checked_next_multiple_of(low) else { continue };
                if variants.len() == 2
                    && !at.is_multiple_of(high)
                    && copies.origin(left, prev) < origin
                    && origin < copies.origin(right, end)
                    && at.checked_add(atom.data.len() as u64).and_then(|stop| stop.checked_next_multiple_of(next))
                        == Some(end)
                    && !copies.lower.contains_key(&(atom, low))
                {
                    splits.push((i, at, atom, low));
                }
            }
        }
        if let [(index, at, atom, low)] = splits.as_slice() {
            copies.lower.insert((*atom, *low), out.addr + *at);
            gaps.remove(*index);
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
    let single = gaps.len() == 1;
    while !gaps.is_empty() {
        let n = gaps.len();
        for (start, end, next) in std::mem::take(&mut gaps) {
            let mut options = zero_options((start, end, next), &zeroes, &alignments, out.size);
            // When the origin moves backwards at the zero, the one
            // available run boundary has already been consumed. There
            // cannot be additional boundary padding before the next value.
            if let Some((&prev, &left)) = occupied.range(..start).next_back() {
                let before = copies.origin(left, prev);
                options.retain(|&(at, atom)| {
                    before < copies.origin(atom, at)
                        || (at + atom.data.len() as u64).checked_next_multiple_of(next) == Some(end)
                });
            }
            // A uniquely named zero can disambiguate an otherwise valid
            // gap. Require the entire independently derived gap candidate,
            // including alignment and ordering. Handle split copies above.
            options.retain(|&(at, atom)| {
                copies.origins[&atom].len() != 1
                    || copies.zero.get(atom.data).is_none_or(|&address| address == out.addr + at)
            });
            if options.is_empty() {
                return Err(Error::Contradiction("unexplained zero atom gap".into()));
            }
            if options.len() == 1 {
                let (at, atom) = options.pop_first().unwrap();
                if single
                    && atom.data == [0]
                    && at + 1 == end
                    && !copies.lower.contains_key(&(atom, 1))
                    && ordered_empty(copies, &occupied, start, at)
                {
                    copies.lower.insert((atom, 1), out.addr + start);
                }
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

impl<'a> Copies<'a> {
    // Prove the entire 16- or 32-class layout from inputs alone. A constant
    // and a terminated string can share a slot only for identical full
    // bytes. Keep their alignment requests and address checks separate.
    fn ordered_classes<const N: usize>(&mut self, out: &Section<'_>, plain: u64) -> Option<()> {
        let mut maxima = [0; N];
        let mut witnessed = [false; 32];
        let mut requests = Vec::new();
        for (&atom, variants) in &self.origins {
            let class = group(atom);
            witnessed[class] |= atom.data.iter().any(|&b| b != 0);
            let g = class % N;
            for (&alignment, &origin) in variants {
                maxima[g] = maxima[g].max(alignment);
                requests.push((g, origin, alignment, atom));
            }
        }
        // Require a nonzero witness in every large class. For a small
        // pool, nonzero atoms must distinguish its order from the large one.
        if N == 32 && witnessed.contains(&false)
            || N == 16 && (0..32).filter(|&g| witnessed[g]).map(|g| g % 16).is_sorted()
        {
            return None;
        }
        requests.sort_unstable();
        let mut cursor = plain;
        let mut previous = None;
        let mut slots = BTreeMap::new();
        let mut locations = Locations::new();
        let mut lower = BTreeMap::new();
        for (g, _, alignment, atom) in requests {
            // A stronger alignment can force another representative.
            // Preserve the first compatible one for later, weaker requests.
            let candidates = slots.entry(atom.data).or_insert_with(Vec::<u64>::new);
            let at = match candidates.iter().copied().find(|at| at.is_multiple_of(alignment)) {
                Some(at) => at,
                _ => {
                    let align = if previous == Some(g) { alignment } else { maxima[g] };
                    let start = cursor.checked_next_multiple_of(align)?;
                    let end = start.checked_add(atom.data.len() as u64)?;
                    if out.data.get(start as usize..end as usize)? != atom.data
                        || out.data[cursor as usize..start as usize].iter().any(|&b| b != 0)
                    {
                        return None;
                    }
                    candidates.push(start);
                    previous = Some(g);
                    cursor = end;
                    start
                }
            };
            let address = out.addr.checked_add(at)?;
            if alignment == *self.origins[&atom].keys().next_back()? {
                locations.insert(atom, address);
            } else {
                lower.insert((atom, alignment), address);
            }
        }
        if cursor != out.size
            || self.zero.iter().any(|(bytes, va)| {
                let atom = Atom::constant(bytes);
                locations.get(&atom) != Some(va)
                    && !lower.range((atom, 1)..=(atom, u64::MAX)).any(|(_, value)| value == va)
            })
        {
            return None;
        }
        self.locations = locations;
        self.lower = lower;
        Some(())
    }

    /// Require a complete class order to disambiguate an empty byte string in padding.
    pub fn check_ordered(&mut self, out: &Section<'_>, plain: u64) -> Result<(), Error> {
        self.check_layout(out, plain, true)
    }

    /// Prove disjoint aligned witnesses for the tail after ordinary bytes.
    pub fn check(&mut self, out: &Section<'_>, plain: u64) -> Result<(), Error> {
        self.check_layout(out, plain, false)
    }

    fn check_layout(&mut self, out: &Section<'_>, plain: u64, ordered_only: bool) -> Result<(), Error> {
        self.lower.clear();
        self.locations.clear();
        if out.size != out.data.len() as u64 || out.addr.checked_add(out.size).is_none() || plain >= out.size {
            return Err(Error::Contradiction("mixed pool extent".into()));
        }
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
        if self.ordered_classes::<32>(out, plain).is_none() && self.ordered_classes::<16>(out, plain).is_none() {
            self.locations = locate(&required, self, out, plain, ordered_only)?;
        }
        Ok(())
    }
}

#[test]
fn aligned_neighbour_cannot_hide_a_nonzero_suffix() {
    // A Rust link also contains stronger copies of each spelling.
    // The leading six bytes leave the adjacent names unaligned.
    let mut copies = Copies::default();
    for (i, (data, alignment)) in [
        (b"aaaaaa".as_slice(), 1),
        (b".plt", 1),
        (b".plt.got", 1),
        (b"bb", 8),
        (b".got", 1),
        (b".plt", 4),
        (b".got", 4),
        (b".plt.got", 8),
    ]
    .into_iter()
    .enumerate()
    {
        copies.record_constant(data, alignment, (0, i), 0);
    }
    let data = b"aaaaaa.plt.got\0\0bb";
    let out = Section {
        name: b".rodata",
        kind: 1,
        flags: 2,
        addr: 0,
        offset: 0,
        size: data.len() as u64,
        align: 8,
        entsize: 0,
        link: 0,
        info: 0,
        data,
    };
    let mut occupied = Occupied::from([(0, Atom::constant(b"aaaaaa")), (16, Atom::constant(b"bb"))]);
    copies.claim(&mut occupied, &Index::new(&out, 0), &[]).unwrap();
    assert_eq!(occupied[&6].data, b".plt.got");
    assert_eq!(copies.lower.len(), 1);
    assert_eq!(copies.lower[&(Atom::constant(b".plt.got"), 1)], 6);
}

#[test]
fn indexed_sites_match_a_complete_search_even_when_pair_buckets_collide() {
    fn binary(row: usize, n: usize) -> Vec<u8> {
        (0..n).map(|i| if row & (1 << i) == 0 { 0 } else { 255 }).collect()
    }
    for row in 0..128 {
        let data = binary(row, 7);
        let out = Section {
            name: b".rodata",
            kind: 1,
            flags: 2,
            addr: 0,
            offset: 0,
            size: data.len() as u64,
            align: 8,
            entsize: 0,
            link: 0,
            info: 0,
            data: &data,
        };
        for plain in 0..7 {
            let index = Index::new(&out, plain);
            for len in 2..=4 {
                for n in 0..(1 << len) {
                    let needle = binary(n, len);
                    for align in [1, 2, 4, 8] {
                        let scan =
                            (plain..out.size).filter(|&p| p % align == 0 && data[p as usize..].starts_with(&needle));
                        assert!(index.find(&needle, align).eq(scan));
                    }
                }
            }
        }
    }
}

#[cfg(kani)]
mod proofs {
    use super::{Sweep, candidate};

    // Induction step over any start-sorted prefix. Only the two
    // greatest ends are needed to distinguish zero, one and many.
    #[kani::proof]
    fn exclusive_byte_survives_nested_candidates() {
        let (first, second, start, end, next, x): (u64, u64, u64, u64, u64, u64) = kani::any();
        kani::assume(second <= first && start < end && start <= next);
        let mut sweep = Sweep { owner: 0, furthest: first, second };
        let span = sweep.advance(1, start, end, next);
        let prior = u8::from(x < first) + u8::from(x < second);
        let incoming = u8::from(x < end);
        let unique = x >= start && x < next && prior + incoming == 1;
        assert_eq!(span.contains(&x), unique);
        if unique {
            assert_eq!(sweep.owner, usize::from(x < end));
        }
        assert_eq!(sweep.furthest, first.max(end));
        assert_eq!(sweep.second, first.min(end.max(second)));
        kani::cover!(unique && second < start && end <= x && x < first, "outer tail after an inner interval");
        kani::cover!(start == next && first == end, "tied starts and ends");
    }

    #[kani::proof]
    fn candidate_excludes_prefix_and_wraparound() {
        let (position, prefix, plain, shift): (u64, u64, u64, u8) = kani::any();
        kani::assume(shift < 64);
        let align = 1u64 << shift;
        let result = candidate(position, prefix, plain, align);
        let exact = i128::from(position) - i128::from(prefix);
        let valid = exact >= i128::from(plain) && exact & i128::from(align - 1) == 0;
        assert_eq!(result.map(i128::from), valid.then_some(exact));
        kani::cover!(position < prefix && shift == 0, "pair before implied atom start");
        kani::cover!(result == Some(1 << 63) && shift == 63, "highest power-of-two alignment");
    }
}
