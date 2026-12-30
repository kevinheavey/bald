//! The table of names, by open addressing with linear probing. A slot has the
//! upper half of a name's hash above a number: the place of a definition while
//! threads insert, then the name's ID.

pub const EMPTY: u64 = u64::MAX;

/// What the table asks of a name.
pub trait Name: Copy {
    fn hash(self) -> u64;
    fn is(self, other: Self) -> bool;
}

/// Slots of a table that other threads may be changing.
pub trait Slots {
    /// A power of two.
    fn count(&self) -> usize;
    fn load(&mut self, slot: usize) -> u64;
    /// Give an empty slot this value. Returns what the slot held.
    fn claim(&mut self, slot: usize, new: u64) -> u64;
    /// Give a slot this value if that is lower.
    fn lower(&mut self, slot: usize, new: u64);
}

/// The slots of one thread.
impl Slots for Vec<u64> {
    #[inline]
    fn count(&self) -> usize {
        self.len()
    }
    #[inline]
    fn load(&mut self, slot: usize) -> u64 {
        self[slot]
    }
    #[inline]
    fn claim(&mut self, slot: usize, new: u64) -> u64 {
        let held = self[slot];
        if held == EMPTY {
            self[slot] = new;
        }
        held
    }
    #[inline]
    fn lower(&mut self, slot: usize, new: u64) {
        if new < self[slot] {
            self[slot] = new;
        }
    }
}

#[inline]
pub fn entry(hash: u64, number: usize) -> u64 {
    hash >> 32 << 32 | number as u64
}

#[inline]
pub fn number(entry: u64) -> usize {
    entry as u32 as usize
}

/// The slot of the name with this hash, which gets `place` unless it holds a
/// lower number. `is` says whether the name with a number is that name.
#[inline]
pub fn insert<S: Slots, F: Fn(usize) -> bool>(slots: &mut S, hash: u64, place: usize, is: F) -> usize {
    let mask = slots.count() - 1;
    let new = entry(hash, place);
    let mut slot = hash as usize & mask;
    loop {
        let mut held = slots.load(slot);
        if held == EMPTY {
            held = slots.claim(slot, new);
            if held == EMPTY {
                return slot;
            }
        }
        if held >> 32 == hash >> 32 && is(number(held)) {
            if new < held {
                slots.lower(slot, new);
            }
            return slot;
        }
        slot = (slot + 1) & mask;
    }
}

/// The number of the name with this hash.
#[inline]
pub fn find<F: Fn(usize) -> bool>(slots: &[u64], hash: u64, is: F) -> Option<usize> {
    let mask = slots.len() - 1;
    let mut slot = hash as usize & mask;
    loop {
        let held = slots[slot];
        if held == EMPTY {
            return None;
        }
        if held >> 32 == hash >> 32 && is(number(held)) {
            return Some(number(held));
        }
        slot = (slot + 1) & mask;
    }
}

/// Names with their numbers.
pub struct Numbered<N> {
    pub slots: Vec<u64>,
    pub names: Vec<N>,
    /// Every name's first member defining it.
    pub definers: Vec<usize>,
    /// The number of each definition's name.
    pub ids: Vec<u32>,
}

/// Number the names of one member.
#[inline]
fn number_member<N: Name>(to: &mut Numbered<N>, member: usize, defined: &[N]) {
    for &name in defined {
        let next = to.names.len();
        let names = &to.names;
        let slot = insert(&mut to.slots, name.hash(), next, |id| names[id].is(name));
        let id = number(to.slots[slot]);
        if id == next {
            to.names.push(name);
            to.definers.push(member);
        }
        to.ids.push(id as u32);
    }
}

/// Number the names that members define, `count` definitions in all, in the
/// order in which they come first.
pub fn number_all<N: Name>(members: &[&[N]], slots: usize, count: usize) -> Numbered<N> {
    let mut to =
        Numbered { slots: vec![EMPTY; slots], names: Vec::new(), definers: Vec::new(), ids: Vec::with_capacity(count) };
    for (member, defined) in members.iter().enumerate() {
        number_member(&mut to, member, defined);
    }
    to
}
