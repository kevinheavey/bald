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
    words: &'p mut [u64],
    spilled: &'p [Member],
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

    /// The first `names` names, `width` of them at a time.
    pub(crate) fn parts(&mut self, width: usize, names: usize) -> impl Iterator<Item = Words<'_>> {
        let spilled = &self.spilled[..];
        self.words[..names].chunks_mut(width).map(move |words| Words { words, spilled })
    }

    /// Whether `member` packs into a name's word.
    pub fn packs(member: Member) -> bool {
        pack(member).is_some()
    }

    /// Give each name its entry of `first`, unless that is `u32::MAX`, and
    /// return what `fetched` makes of those that are not settled and that
    /// `wanted` holds for, which now are. `member` is an entry's: one that
    /// packs.
    pub fn provide_all<T: Send>(
        &mut self,
        par: &bald_par::Par,
        first: Vec<u32>,
        member: impl Fn(u32) -> Member + Sync,
        wanted: impl Fn(usize) -> bool + Sync,
        fetched: impl Fn(u32, usize) -> T + Sync,
    ) -> Vec<T> {
        (par.iter_mut(&mut self.words).zip(first).enumerate())
            .filter(|(_, (_, first))| *first != u32::MAX)
            .filter_map(|(id, (word, first))| {
                let settled = *word & SETTLED;
                let fetch = settled == 0 && wanted(id);
                let packed = pack(member(first)).expect("the caller checked that it packs");
                *word = settled | packed | if fetch { SETTLED } else { 0 };
                fetch.then(|| fetched(first, id))
            })
            .collect()
    }
}
