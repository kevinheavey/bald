//! What provides each name: the archive member of the first library read.
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};

/// An archive's slot, and a member's offset in it.
pub type Member = (usize, u64);

/// A name's word: its provider, packed, and whether it is settled; one word,
/// as a separate table and flag cost the walk much time.
const SETTLED: u64 = 1 << 63;
/// A provider kept in `spilled`, at the index in the low bits.
const SPILLED: u64 = 1 << 62;
/// No library read provides the name.
const NONE: u64 = SETTLED - 1;
/// Below `SPILLED`, a provider is its slot above its offset's bits.
const OFFSET_BITS: u32 = 43;

/// The provider of each name that some library read defines. A name is
/// settled once a fetch is queued for it, or it has a fallback: no fetch.
#[derive(Clone, Default)]
pub struct Providers {
    words: Vec<u64>,
    /// Providers too large to pack.
    spilled: Vec<Member>,
}

fn pack((slot, offset): Member) -> Option<u64> {
    let slot = u64::try_from(slot).ok()?;
    (slot < SPILLED >> OFFSET_BITS && offset < 1 << OFFSET_BITS).then_some((slot << OFFSET_BITS) | offset)
}

/// The provider in `word`, if a library read provides its name.
fn unpack(spilled: &[Member], word: u64) -> Option<Member> {
    let word = word & !SETTLED;
    if word == NONE {
        None
    } else if word & SPILLED != 0 {
        Some(spilled[(word & !SPILLED) as usize])
    } else {
        Some(((word >> OFFSET_BITS) as usize, word & ((1 << OFFSET_BITS) - 1)))
    }
}

/// The words of some names next to each other.
pub(crate) struct Words<'p> {
    pub words: &'p mut [u64],
    pub spilled: &'p [Member],
}

/// What a reference to an undefined name does.
pub(crate) enum Reference {
    Fetch(Member),
    /// The name is settled.
    Nothing,
    /// No library read provides the name.
    Miss,
}

impl Words<'_> {
    /// Refer to the name `at` its place here, which nothing defines.
    pub fn refer(&mut self, at: usize) -> Reference {
        let word = &mut self.words[at];
        if *word & SETTLED != 0 {
            return Reference::Nothing;
        }
        let Some(member) = unpack(self.spilled, *word) else { return Reference::Miss };
        *word |= SETTLED;
        Reference::Fetch(member)
    }
}

impl Providers {
    /// For `names` names, with no library read.
    pub fn new(par: &bald_par::Par, names: usize) -> Self {
        // Members read ahead add names: room for those avoids a copy.
        let mut words = Vec::with_capacity(names + names / 2);
        bald_parallel_write::grow_to(par, &mut words, names, NONE);
        Self { words, spilled: Vec::new() }
    }

    /// `self.clone()` by every worker, for at least `names` names.
    pub fn copy(&self, par: &bald_par::Par, names: usize) -> Self {
        let mut words = Vec::with_capacity(names.max(self.words.len()));
        par.extend(&mut words, par.iter(&self.words).with_min_len(1 << 14).copied());
        bald_parallel_write::grow_to(par, &mut words, names, NONE);
        Self { words, spilled: self.spilled.clone() }
    }

    /// How many names there is room for.
    pub fn names(&self) -> usize {
        self.words.len()
    }

    /// Make room for `names` names.
    pub fn grow_to(&mut self, names: usize) {
        if names > self.words.len() {
            self.words.resize(names, NONE);
        }
    }

    pub fn settled(&self, id: usize) -> bool {
        self.words[id] & SETTLED != 0
    }

    pub fn settle(&mut self, id: usize) {
        self.grow_to(id + 1);
        self.words[id] |= SETTLED;
    }

    /// Whether a library read provides `id`.
    pub fn provides(&self, id: usize) -> bool {
        self.words.get(id).is_some_and(|&word| word & !SETTLED != NONE)
    }

    /// Make `member` `id`'s provider, keeping whether `id` is settled.
    pub fn provide(&mut self, id: usize, member: Member) {
        let packed = match pack(member) {
            Some(packed) => packed,
            None => {
                let at = self.spilled.len() as u64;
                assert!(at < SPILLED - 1);
                self.spilled.push(member);
                SPILLED | at
            }
        };
        self.words[id] = (self.words[id] & SETTLED) | packed;
    }

    pub fn provider(&self, id: usize) -> Option<Member> {
        unpack(&self.spilled, *self.words.get(id)?)
    }

    /// The words of the first `names` names, and the members that don't fit in one.
    pub(crate) fn first(&mut self, names: usize) -> (&mut [u64], &[Member]) {
        (&mut self.words[..names], &self.spilled)
    }

    /// Whether `member` packs into a name's word.
    pub fn packs(member: Member) -> bool {
        pack(member).is_some()
    }

    /// Give each name its entry of `first`, unless that is `u32::MAX`, and
    /// return those that are not settled and that `wanted` holds for, which
    /// now are. `member` is an entry's: one that packs.
    pub fn provide_all(
        &mut self,
        par: &bald_par::Par,
        first: &[u32],
        member: &(impl Fn(u32) -> Member + Sync),
        wanted: &(impl Fn(usize) -> bool + Sync),
    ) -> Vec<(u32, usize)> {
        let width = 1 << crate::WIDTH_BITS;
        let mut found: Vec<Vec<(u32, usize)>> = Vec::new();
        found.resize_with(self.words.len().div_ceil(width), Vec::new);
        let parts = par.chunks_mut(&mut self.words[..], width).zip(par.iter_mut(&mut found[..]));
        parts.enumerate().for_each(|(part, (words, found))| {
            *found = provide_part(words, first, part * width, member, wanted);
        });
        let mut fetches = Vec::new();
        for part in found {
            fetches.extend(part);
        }
        fetches
    }
}

/// [`Providers::provide_all`] for the names from `start` on, whose words these are.
/// `first` has an entry for every name.
fn provide_part(
    words: &mut [u64],
    first: &[u32],
    start: usize,
    member: &impl Fn(u32) -> Member,
    wanted: &impl Fn(usize) -> bool,
) -> Vec<(u32, usize)> {
    let mut fetches = Vec::new();
    for (at, &entry) in first[start..start + words.len()].iter().enumerate() {
        let id = start + at;
        if entry == u32::MAX {
            continue;
        }
        let settled = words[at] & SETTLED;
        let packed = pack(member(entry)).expect("the caller checked that it packs");
        if settled == 0 && wanted(id) {
            words[at] = SETTLED | packed;
            fetches.push((entry, id));
        } else {
            words[at] = settled | packed;
        }
    }
    fetches
}
