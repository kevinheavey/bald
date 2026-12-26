//! Which atoms of a Mach-O link share the bytes of another.
//!
//! Nearly every pass asks this of every atom, and few atoms are folded: a
//! bit per atom answers, and the atom that stands for a folded one is in an
//! array beside it. Both are in the order of the atoms.
use bald_macho_ids::AtomId;
use bald_parallel_write::SharedMut;
use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// Atoms that one job sets up, in whole words of bits.
const RUN: usize = 1 << 14;

/// A map from each folded atom to its representative.
#[derive(Default)]
pub struct Folds {
    /// The place of each object's first atom, then the number of atoms.
    starts: Vec<u32>,
    /// Whether the atom at each place is folded.
    folded: Vec<AtomicU64>,
    /// The representative of each folded atom.
    to: Vec<AtomId>,
    len: usize,
}

impl Folds {
    /// No folds yet, of objects with these numbers of atoms.
    pub fn of_objects(par: &bald_par::Par, atoms: impl IntoIterator<Item = usize>) -> Self {
        let starts = starts(atoms);
        let count = starts[starts.len() - 1] as usize;
        let folded = par.into_iter(0..count.div_ceil(64)).with_min_len(RUN / 64).map(|_| AtomicU64::new(0)).collect();
        let nothing = AtomId::from_indices_unchecked(0, 0);
        let to = par.into_iter(0..count).with_min_len(RUN).map(|_| nothing).collect();
        Self { starts, folded, to, len: 0 }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn place(&self, atom: AtomId) -> Option<usize> {
        place(&self.starts, atom)
    }

    #[inline]
    fn is_folded(&self, place: usize) -> bool {
        self.folded[place / 64].load(Relaxed) >> (place % 64) & 1 != 0
    }

    #[inline]
    pub fn contains_key(&self, atom: &AtomId) -> bool {
        self.len != 0 && self.place(*atom).is_some_and(|place| self.is_folded(place))
    }

    #[inline]
    pub fn get(&self, atom: &AtomId) -> Option<&AtomId> {
        let place = self.place(*atom).filter(|&place| self.is_folded(place))?;
        Some(&self.to[place])
    }

    /// Fold `atom` into `representative`, whatever it was folded into.
    pub fn insert(&mut self, atom: AtomId, representative: AtomId) {
        let place = self.place(atom).unwrap_or_else(|| self.make_room(atom));
        let word = self.folded[place / 64].get_mut();
        self.len += usize::from(*word >> (place % 64) & 1 == 0);
        *word |= 1 << (place % 64);
        self.to[place] = representative;
    }

    pub fn remove(&mut self, atom: &AtomId) {
        if let Some(place) = self.place(*atom).filter(|&place| self.is_folded(place)) {
            *self.folded[place / 64].get_mut() &= !(1 << (place % 64));
            self.len -= 1;
        }
    }

    /// Keep the folds of the atoms that `keep` accepts.
    pub fn retain(&mut self, par: &bald_par::Par, keep: impl Fn(AtomId) -> bool + Sync) {
        let gone: Vec<AtomId> = par
            .into_iter(0..self.objects())
            .flat_map_iter(|object| self.of_object(object).map(|(atom, _)| atom))
            .filter(|&atom| !keep(atom))
            .collect();
        for atom in gone {
            self.remove(&atom);
        }
    }

    /// Room for an atom that the numbers given to `of_objects` leave out.
    #[cold]
    fn make_room(&mut self, atom: AtomId) -> usize {
        let object = atom.object().index();
        let mut atoms: Vec<usize> = self.starts.windows(2).map(|ends| (ends[1] - ends[0]) as usize).collect();
        atoms.resize(atoms.len().max(object + 1), 0);
        atoms[object] = atoms[object].max((atom.section().index() + 1).next_power_of_two());
        let starts = starts(atoms);
        let count = starts[starts.len() - 1] as usize;
        let mut grown = Self {
            starts,
            folded: std::iter::repeat_with(Default::default).take(count.div_ceil(64)).collect(),
            to: vec![atom; count],
            len: 0,
        };
        grown.extend(self.iter());
        *self = grown;
        self.starts[object] as usize + atom.section().index()
    }

    /// Fold the first of each pair into the second. Of several with the same
    /// atom, any one counts.
    pub fn extend_unique(&mut self, par: &bald_par::Par, pairs: &[(AtomId, AtomId)]) {
        if pairs.iter().any(|&(atom, _)| self.place(atom).is_none()) {
            return self.extend(pairs.iter().copied());
        }
        let mut to = std::mem::take(&mut self.to);
        let shared = SharedMut::new(&mut to);
        let new = (par.iter(pairs).with_min_len(RUN / 16))
            .filter(|&&(atom, representative)| {
                let place = self.place(atom).expect("every atom has a place");
                let bit = 1 << (place % 64);
                let new = self.folded[place / 64].fetch_or(bit, Relaxed) & bit == 0;
                if new {
                    // SAFETY: the place is in bounds. Only one thread sets
                    // its bit, and nothing reads `to` before they have joined.
                    unsafe { shared.write(place, representative) };
                }
                new
            })
            .count();
        self.to = to;
        self.len += new;
    }

    /// Take over the folds of `other`, which count where both fold an atom.
    pub fn merge(&mut self, par: &bald_par::Par, other: Self) {
        if self.starts != other.starts {
            return self.extend(other.iter());
        }
        if other.is_empty() {
            return;
        }
        self.len = (par.iter_mut(&mut self.folded).zip(par.chunks_mut(&mut self.to, 64)))
            .zip(par.iter(&other.folded).zip(par.chunks(&other.to, 64)))
            .with_min_len(RUN / 64)
            .map(|((folded, to), (others, from))| {
                let mut left = others.load(Relaxed);
                let all = *folded.get_mut() | left;
                *folded.get_mut() = all;
                while left != 0 {
                    let at = left.trailing_zeros() as usize;
                    to[at] = from[at];
                    left &= left - 1;
                }
                all.count_ones() as usize
            })
            .sum();
    }

    /// The atoms that share their bytes: the folded ones and those that
    /// stand for them.
    pub fn sharing(&self, par: &bald_par::Par) -> Sharing<'_> {
        if self.is_empty() {
            return Sharing { starts: &[], atoms: Vec::new() };
        }
        let atoms: Vec<AtomicU64> =
            par.iter(&self.folded).with_min_len(RUN / 64).map(|word| AtomicU64::new(word.load(Relaxed))).collect();
        par.into_iter(0..self.objects()).for_each(|object| {
            for (_, representative) in self.of_object(object) {
                if let Some(place) = place(&self.starts, representative) {
                    let bit = 1 << (place % 64);
                    // Many atoms fold into the same few.
                    if atoms[place / 64].load(Relaxed) & bit == 0 {
                        atoms[place / 64].fetch_or(bit, Relaxed);
                    }
                }
            }
        });
        Sharing { starts: &self.starts, atoms }
    }

    /// The number of objects with room for atoms.
    pub fn objects(&self) -> usize {
        self.starts.len().saturating_sub(1)
    }

    /// The folded atoms of an object, in order, and their representatives.
    pub fn of_object(&self, object: usize) -> impl Iterator<Item = (AtomId, AtomId)> + '_ {
        let (start, end) = (self.starts[object] as usize, self.starts[object + 1] as usize);
        let words = if self.is_empty() || start == end { 0..0 } else { start / 64..end.div_ceil(64) };
        words.flat_map(move |word| {
            let mut left = self.folded[word].load(Relaxed);
            // The words at both ends may hold other objects' atoms.
            if word == start / 64 {
                left &= u64::MAX << (start % 64);
            }
            if word == end / 64 {
                left &= !(u64::MAX << (end % 64));
            }
            std::iter::from_fn(move || {
                let place = word * 64 + (left != 0).then(|| left.trailing_zeros() as usize)?;
                left &= left - 1;
                Some((AtomId::from_indices_unchecked(object, place - start), self.to[place]))
            })
        })
    }

    /// Every folded atom, in order, and its representative.
    pub fn iter(&self) -> impl Iterator<Item = (AtomId, AtomId)> + '_ {
        (0..self.objects()).flat_map(|object| self.of_object(object))
    }
}

/// See [`Folds::sharing`].
pub struct Sharing<'a> {
    starts: &'a [u32],
    atoms: Vec<AtomicU64>,
}

impl Sharing<'_> {
    #[inline]
    pub fn contains(&self, atom: AtomId) -> bool {
        place(self.starts, atom).is_some_and(|place| self.atoms[place / 64].load(Relaxed) >> (place % 64) & 1 != 0)
    }
}

#[inline]
fn place(starts: &[u32], atom: AtomId) -> Option<usize> {
    let object = atom.object().index();
    let end = *starts.get(object + 1)?;
    let place = starts[object] as usize + atom.section().index();
    (place < end as usize).then_some(place)
}

fn starts(atoms: impl IntoIterator<Item = usize>) -> Vec<u32> {
    let mut count = 0;
    let ends = atoms.into_iter().map(|atoms| {
        count += atoms;
        u32::try_from(count).expect("too many Mach-O atoms")
    });
    std::iter::once(0).chain(ends).collect()
}

impl Extend<(AtomId, AtomId)> for Folds {
    fn extend<T: IntoIterator<Item = (AtomId, AtomId)>>(&mut self, pairs: T) {
        for (atom, representative) in pairs {
            self.insert(atom, representative);
        }
    }
}

impl FromIterator<(AtomId, AtomId)> for Folds {
    fn from_iter<T: IntoIterator<Item = (AtomId, AtomId)>>(pairs: T) -> Self {
        let mut folds = Self::default();
        folds.extend(pairs);
        folds
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    fn same(folds: &Folds, model: &BTreeMap<AtomId, AtomId>) {
        assert_eq!(folds.len(), model.len());
        assert_eq!(folds.is_empty(), model.is_empty());
        assert!(folds.iter().eq(model.iter().map(|(&atom, &to)| (atom, to))));
        for object in 0..8 {
            for section in 0..200 {
                let atom = AtomId::from_indices_unchecked(object, section);
                assert_eq!(folds.get(&atom), model.get(&atom));
                assert_eq!(folds.contains_key(&atom), model.contains_key(&atom));
            }
        }
    }

    /// Objects of no atoms, of a part of a word, and of several words.
    const ATOMS: [usize; 6] = [3, 0, 64, 130, 1, 61];

    fn pairs(step: usize) -> Vec<(AtomId, AtomId)> {
        let atoms: Vec<AtomId> = (ATOMS.iter().enumerate())
            .flat_map(|(object, &atoms)| (0..atoms).map(move |at| AtomId::from_indices_unchecked(object, at)))
            .collect();
        (0..atoms.len()).step_by(step).map(|at| (atoms[at], atoms[(at * 7 + step) % atoms.len()])).collect()
    }

    #[test]
    fn every_way_to_fill_the_map_matches_an_ordered_one() {
        bald_test_support_par::par(|par| {
            for step in [1, 2, 5, 63] {
                let pairs = pairs(step);
                let model: BTreeMap<_, _> = pairs.iter().copied().collect();
                let mut folds = Folds::of_objects(par, ATOMS);
                same(&folds, &BTreeMap::new());
                folds.extend_unique(par, &pairs);
                same(&folds, &model);
                let sharing = folds.sharing(par);
                for (object, atoms) in ATOMS.into_iter().enumerate() {
                    for atom in (0..atoms).map(|at| AtomId::from_indices_unchecked(object, at)) {
                        let shares = model.contains_key(&atom) || model.values().any(|&to| to == atom);
                        assert_eq!(sharing.contains(atom), shares);
                    }
                }
                // Without room at first.
                same(&pairs.iter().copied().collect(), &model);
                let mut grown = Folds::default();
                grown.extend_unique(par, &pairs);
                same(&grown, &model);
            }
        });
    }

    #[test]
    fn merged_removed_and_filtered_folds_match_an_ordered_map() {
        bald_test_support_par::par(|par| {
            for sized in [false, true] {
                let (few, many) = (pairs(6), pairs(4));
                let mut folds = Folds::of_objects(par, ATOMS);
                folds.extend_unique(par, &few);
                let mut others = if sized { Folds::of_objects(par, ATOMS) } else { Folds::default() };
                others.extend(many.iter().copied());
                folds.merge(par, others);
                let mut model: BTreeMap<_, _> = few.iter().chain(&many).copied().collect();
                same(&folds, &model);
                folds.retain(par, |atom| atom.section().index() % 3 != 0);
                model.retain(|atom, _| atom.section().index() % 3 != 0);
                same(&folds, &model);
                let (&atom, _) = model.iter().nth(5).unwrap();
                model.remove(&atom);
                folds.remove(&atom);
                folds.remove(&atom);
                same(&folds, &model);
                let elsewhere = AtomId::from_indices_unchecked(7, 150);
                folds.insert(elsewhere, atom);
                model.insert(elsewhere, atom);
                same(&folds, &model);
            }
        });
    }
}
