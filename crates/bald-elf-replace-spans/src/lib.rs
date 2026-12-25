//! Sets of address ranges a re-placing patch looks addresses up in.

pub mod cursor;

use std::num::NonZeroU64;
use std::ops::Bound::{Excluded, Unbounded};

/// Address ranges, for quick lookups.
pub struct Spans(Vec<Occupied>);

impl Spans {
    /// Build the union of the bytes covered by the input (start, size) ranges.
    pub fn new(ranges: impl IntoIterator<Item = (u64, u64)>) -> Self {
        Self::from_occupied(ranges.into_iter().filter_map(|(first, size)| Occupied::new(first, size)).collect())
    }

    #[inline]
    fn from_occupied(mut spans: Vec<Occupied>) -> Self {
        spans.sort_unstable_by_key(|span| span.first);
        if let Some(mut current) = spans.first().copied() {
            // Write each merged span once, when a gap ends it.
            let mut written = 0;
            for read in 1..spans.len() {
                let next = spans[read];
                if !current.join_if_connected(next) {
                    spans[written] = current;
                    written += 1;
                    current = next;
                }
            }
            spans[written] = current;
            spans.truncate(written + 1);
        }
        Self(spans)
    }

    pub fn contains(&self, address: u64) -> bool {
        last_eligible(&self.0, |span| span.first <= address).is_some_and(|span| span.last >= address)
    }
}

/// Test addresses against the mathematical exclusive end, even above u64::MAX.
fn before_end(start: u64, size: u64) -> impl Fn(u64) -> bool {
    let end = start.checked_add(size);
    move |at| end.is_none_or(|end| at < end)
}

/// Inclusive endpoints of a nonempty occupied range.
#[derive(Clone, Copy)]
struct Occupied {
    first: u64,
    last: u64,
}

impl Occupied {
    fn new(first: u64, size: u64) -> Option<Self> {
        Some(Self { first, last: first.saturating_add(size.checked_sub(1)?) })
    }

    /// For byte membership, adjacent spans can share one index entry.
    /// The caller orders the spans by first address.
    fn join_if_connected(&mut self, next: Self) -> bool {
        if next.first.saturating_sub(1) > self.last {
            return false;
        }
        self.last = self.last.max(next.last);
        true
    }

    /// Join overlapping spans. Adjacent spans keep their common boundary.
    fn union(self, other: Self) -> Self {
        Self { first: self.first.min(other.first), last: self.last.max(other.last) }
    }
}

/// Whether two recorded ranges share a representable byte address.
pub fn ranges_overlap(a: (u64, u64), b: (u64, u64)) -> bool {
    let (Some(a), Some(b)) = (Occupied::new(a.0, a.1), Occupied::new(b.0, b.1)) else { return false };
    a.first <= b.last && b.first <= a.last
}

/// Whether two different recorded objects own any one byte. The promotion
/// check runs once on the final records, including retained thunks and slots.
pub fn owners_overlap(ranges: impl Iterator<Item = (usize, u64, u64)>) -> bool {
    let mut sorted: Vec<_> = ranges
        .filter_map(|(owner, start, size)| Occupied::new(start, size).map(|r| (r.first, r.last, owner)))
        .collect();
    sorted.sort_unstable();
    let mut active = None;
    sorted.into_iter().any(|(first, last, owner)| owner_conflict(&mut active, first, last, owner))
}

// Until a collision, all still-active spans at the next start belong to the same owner.
fn owner_conflict(active: &mut Option<(usize, u64)>, first: u64, last: u64, owner: usize) -> bool {
    if let Some((before, end)) = active
        && first <= *end
    {
        if *before != owner {
            return true;
        }
        *end = (*end).max(last);
    } else {
        *active = Some((owner, last));
    }
    false
}

/// Ranges (start, size) taken one at a time and asked, as they come,
/// whether one meets another: with many objects laid out again there are
/// too many to look through for each section.
#[derive(Default)]
pub struct Taken {
    all: Vec<(u64, u64)>,
    /// Disjoint nonempty spans keyed by last byte. Their starts increase in
    /// the same order, so the first eligible span decides an overlap query.
    spans: std::collections::BTreeMap<u64, u64>,
    // Inserting above every occupied byte skips the overlap search.
    greatest_last: u64,
    /// Where the ranges of no size are.
    points: std::collections::BTreeMap<u64, ()>,
}

impl Taken {
    pub fn push(&mut self, (start, size): (u64, u64)) {
        self.all.push((start, size));
        let Some(mut span) = Occupied::new(start, size) else {
            self.points.insert(start, ());
            return;
        };
        let may_overlap = span.first <= self.greatest_last;
        self.greatest_last = self.greatest_last.max(span.last);
        if may_overlap {
            while let Some((&to, &at)) = self.spans.range(span.first..).next() {
                if at > span.last {
                    break;
                }
                span = span.union(Occupied { first: at, last: to });
                if span.last == to {
                    // The union replaces this entry.
                    break;
                }
                self.spans.remove(&to);
            }
        }
        self.spans.insert(span.last, span.first);
    }

    /// Whether a range taken has `start < at + len && at < start + size`.
    #[inline]
    pub fn meets(&self, start: u64, size: u64) -> bool {
        let inside_end = before_end(start, size);
        let hits_span = start <= self.greatest_last && {
            // A dense set of sections can coalesce into a single entry.
            let span =
                if self.spans.len() == 1 { self.spans.first_key_value() } else { self.spans.range(start..).next() };
            span.is_some_and(|(_, &at)| inside_end(at))
        };
        hits_span
            || size > 1
                && self.points.range((Excluded(start), Unbounded)).next().is_some_and(|(&at, ())| at - start < size)
    }

    /// Tells whether one range taken holds the whole of (start, size).
    pub fn holds(self) -> impl Fn(u64, u64) -> bool {
        holding_index(self.all)
    }
}

/// Tells whether one of `ranges` (start, size) holds the whole of a range
/// asked about: an object of thousands of sections asks for each of them.
pub fn holding(ranges: impl Iterator<Item = (u64, u64)>) -> impl Fn(u64, u64) -> bool {
    holding_index(ranges.collect())
}

fn holding_index(mut ranges: Vec<(u64, u64)>) -> impl Fn(u64, u64) -> bool {
    ranges.sort_unstable_by_key(|&(at, _)| at);
    // A range inside the previous owner cannot extend its reach. The
    // retained ends increase, so only the last eligible owner needs testing.
    ranges.dedup_by(|next, previous| holds_from(*previous, next.0, next.1));
    move |start, size| {
        last_eligible(&ranges, |&(at, _)| at <= start).is_some_and(|&owner| holds_from(owner, start, size))
    }
}

fn last_eligible<T>(mut entries: &[T], eligible: impl Fn(&T) -> bool) -> Option<&T> {
    if !eligible(entries.first()?) {
        return None;
    }
    // Each window starts with an eligible entry. Both halves have the same
    // length, sharing the middle entry when the length is odd.
    while entries.len() > 1 {
        let half = entries.len() / 2;
        entries = std::hint::select_unpredictable(
            eligible(&entries[half]),
            &entries[half..],
            &entries[..entries.len() - half],
        );
    }
    entries.first()
}

/// Containment once the owner is known to start at or before `start`.
fn holds_from((at, len): (u64, u64), start: u64, size: u64) -> bool {
    let (max_offset, too_large) = len.overflowing_sub(size);
    // Test both bounds without branching on the requested size.
    !too_large & (start - at <= max_offset)
}

// Keep the best-fit ordering (size, then start). Every stored room has a
// representable exclusive end, including tails returned to the free list.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Room {
    size: u64,
    start: u64,
}

impl Room {
    fn new(start: u64, size: u64) -> Option<Self> {
        start.checked_add(size)?;
        Some(Self { size, start })
    }

    fn place(self, size: u64, align: NonZeroU64) -> Option<(u64, Self)> {
        // The minimum room is tried before the size-filtered search. Skip alignment work if it is too small.
        if self.size < size {
            return None;
        }
        let padding = if align.is_power_of_two() {
            self.start.wrapping_neg() & (align.get() - 1)
        } else {
            padding_needed(self.start, align)
        };
        self.split(size, padding)
    }

    fn split(self, size: u64, padding: u64) -> Option<(u64, Self)> {
        let left = self.size.checked_sub(size)?.checked_sub(padding)?;
        let at = self.start + padding;
        Some((at, Self { start: at + size, size: left }))
    }
}

#[inline]
fn block_offset(address: u64, align: NonZeroU64) -> u64 {
    address % align
}

fn padding_needed(start: u64, align: NonZeroU64) -> u64 {
    let rem = block_offset(start, align);
    if rem == 0 { 0 } else { align.get() - rem }
}

#[derive(Default)]
struct FreeRooms {
    rooms: std::collections::BTreeSet<Room>,
    // Equal-sized ELF sections often repeat the same request after a bounded scan fails.
    last_miss: Option<(u64, NonZeroU64)>,
}

impl FreeRooms {
    fn give(&mut self, room: Room) {
        self.rooms.insert(room);
        // A smaller room falls outside the cached request's search range.
        if self.last_miss.is_some_and(|(size, _)| room.size >= size) {
            self.last_miss = None;
        }
    }

    fn take(&mut self, size: u64, align: NonZeroU64) -> Option<u64> {
        if self.last_miss == Some((size, align)) {
            return None;
        }
        let (at, tail) = if let Some(placed) = self.rooms.first()?.place(size, align) {
            self.rooms.pop_first();
            placed
        } else {
            let mut candidates = self.rooms.range(Room { size, start: 0 }..).take(64);
            let Some((room, placed)) =
                candidates.find_map(|&room| room.place(size, align).map(|placed| (room, placed)))
            else {
                self.last_miss = Some((size, align));
                return None;
            };
            self.rooms.remove(&room);
            placed
        };
        // Removing any room can bring a new candidate into the first 64.
        self.last_miss = None;
        if tail.size >= 16 {
            self.rooms.insert(tail);
        }
        Some(at)
    }
}

/// The places an object's sections had that nothing outside it knows:
/// what it has now goes there again, where it fits, before a patch
/// segment's unused room is taken for it.
#[derive(Default)]
pub struct Own(Vec<FreeRooms>);

impl Own {
    /// A place of a `kind`: only sections that ask for the kind go there.
    pub fn give(&mut self, kind: usize, start: u64, size: u64) {
        let Some(room) = Room::new(start, size) else { return };
        if self.0.len() <= kind {
            self.0.resize_with(kind + 1, FreeRooms::default);
        }
        self.0[kind].give(room);
    }

    /// Where a section that does not stay goes: a place among the kinds, the
    /// first asked first, which `taken` then has, or the unused end of a segment.
    /// One without bytes needs no such place.
    pub fn settle(
        &mut self,
        kinds: &[usize],
        (size, align): (u64, u64),
        end: &mut cursor::Cursor,
        taken: &mut Taken,
    ) -> Result<u64, String> {
        if size != 0
            && let Some(at) = self.take(kinds, size, align)
        {
            taken.push((at, size));
            return Ok(at);
        }
        end.take(size, align)
    }

    /// A place for `size` bytes at `align` among the kinds, the first asked
    /// first: the smallest that has room, which is one of just that size
    /// while there is one. (An object of Rust's has hundreds of exception
    /// tables of a hundred bytes: the first place with room, of the first
    /// few, left those few in slivers, and the tables took new room in
    /// every patch until a segment was full.)
    pub fn take(&mut self, kinds: &[usize], size: u64, align: u64) -> Option<u64> {
        let align = NonZeroU64::new(align).unwrap_or(NonZeroU64::MIN);
        for &kind in kinds {
            if let Some(rooms) = self.0.get_mut(kind)
                && let Some(at) = rooms.take(size, align)
            {
                return Some(at);
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{Own, Taken};

    #[test]
    fn a_section_goes_where_one_of_its_size_was() {
        let mut own = Own::default();
        [(0x100, 0x20), (0x200, 0x40), (0x300, 0x18)].iter().for_each(|&(start, size)| own.give(1, start, size));
        own.give(0, 0x1000, 0x80);
        assert_eq!(own.take(&[1], 0x40, 16), Some(0x200));
        // The smallest with room, and what is left of it if that is much.
        assert_eq!(own.take(&[1], 0x10, 16), Some(0x300));
        assert_eq!(own.take(&[1], 0x10, 16), Some(0x100));
        assert_eq!(own.take(&[1], 0x10, 32), None);
        assert_eq!(own.take(&[1], 0x10, 16), Some(0x110));
        assert_eq!(own.take(&[1], 0x18, 32), None);
        assert_eq!(own.take(&[1, 0], 0x18, 32), Some(0x1000));
        assert_eq!(own.take(&[0], 0x68, 8), Some(0x1018));
        assert_eq!(own.take(&[0], 1, 1), None);
        assert_eq!(own.take(&[2], 1, 1), None);
    }

    #[test]
    fn taken_ranges_answer_as_a_list_does() {
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = |bound: u64| {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % bound
        };
        for _ in 0..200 {
            let mut taken = Taken::default();
            let mut list: Vec<(u64, u64)> = Vec::new();
            for _ in 0..40 {
                let (start, size) = (next(120), next(9));
                let meets = list.iter().any(|&(at, len)| start < at + len && at < start + size);
                assert_eq!(taken.meets(start, size), meets, "{list:?} {start} {size}");
                if next(2) == 0 {
                    taken.push((start, size));
                    list.push((start, size));
                }
            }
            let holds = taken.holds();
            for _ in 0..40 {
                let (start, size) = (next(120), next(9));
                let held = list.iter().any(|&(at, len)| at <= start && start + size <= at + len);
                assert_eq!(holds(start, size), held, "{list:?} {start} {size}");
            }
        }
    }
}
