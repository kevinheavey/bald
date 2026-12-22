//! Turning section contents into utilities: one number per byte substring
//! that several sections share.
use crate::features;
use anyhow::{Result, ensure};
use bald_par::Par;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// Feature lists are split by their top bits, one table per value.
const SHARD_BITS: u32 = 6;
const SHARDS: usize = 1 << SHARD_BITS;

/// A feature this common helps tell which sections are nearly the same.
const COMMON: u32 = 6;

/// One feature: how many sections have it, and its utility if it is one,
/// counted from the first of its shard.
struct Feature {
    count: u32,
    utility: Option<u32>,
}

/// The features of one shard, in order of first appearance.
struct Shard {
    places: FxHashMap<u32, u32>,
    features: Vec<Feature>,
    used: u32,
}

impl Shard {
    fn feature(&self, feature: u32) -> &Feature {
        &self.features[self.places[&feature] as usize]
    }
}

pub(super) struct Utilities {
    /// The utilities of each section.
    pub lists: Vec<Vec<u32>>,
    /// The first section with the same common features, if another has them.
    /// Its utilities stand for this section's, which are dropped.
    pub twins: Vec<Option<u32>>,
}

/// Each shard's part of one sorted feature list.
fn part(list: &[u32], shard: usize) -> &[u32] {
    let start = list.partition_point(|&feature| features::shard(feature, SHARD_BITS) < shard);
    let list = &list[start..];
    &list[..list.partition_point(|&feature| features::shard(feature, SHARD_BITS) == shard)]
}

/// The utilities of each section, numbered from `next`, which advances past
/// them. A feature of one section, or of more than half, is no utility.
/// `pair` looks for sections that are nearly the same.
pub(super) fn utilities(par: &Par, sections: &[&[u8]], pair: bool, next: &mut u32) -> Result<Utilities> {
    ensure!(u32::try_from(sections.len()).is_ok(), "too many compression sections");
    let mut lists: Vec<Vec<u32>> = par.iter(sections).map(|bytes| features::collect(bytes)).collect();
    let most = sections.len() as u32 / 2;
    let mut shards: Vec<Shard> = par
        .into_iter(0..SHARDS)
        .with_max_len(1)
        .map(|shard| {
            let mut places = FxHashMap::<u32, u32>::default();
            let mut counts = Vec::<u32>::new();
            for list in &lists {
                for &feature in part(list, shard) {
                    let place = *places.entry(feature).or_insert_with(|| {
                        counts.push(0);
                        counts.len() as u32 - 1
                    });
                    counts[place as usize] += 1;
                }
            }
            let mut used = 0;
            let features = counts
                .into_iter()
                .map(|count| {
                    let utility = (count > 1 && count <= most).then(|| {
                        used += 1;
                        used - 1
                    });
                    Feature { count, utility }
                })
                .collect();
            Shard { places, features, used }
        })
        .collect();
    for shard in &mut shards {
        let base = next.checked_add(1);
        let last = next.checked_add(shard.used);
        let (Some(base), Some(last)) = (base, last) else {
            anyhow::bail!("too many section-ordering utilities");
        };
        shard.used = base;
        *next = last;
    }
    let find = |feature: u32| &shards[features::shard(feature, SHARD_BITS)];
    let twins =
        if pair { twins(par, &lists, |feature| find(feature).feature(feature).count) } else { vec![None; lists.len()] };
    par.iter_mut(&mut lists).zip(par.iter(&twins)).for_each(|(list, twin)| {
        if twin.is_some() {
            *list = Vec::new();
        }
        list.retain_mut(|feature| {
            let shard = find(*feature);
            let utility = shard.feature(*feature).utility;
            *feature = utility.map_or(0, |utility| shard.used + utility);
            utility.is_some()
        });
    });
    Ok(Utilities { lists, twins })
}

/// Pair each section with the first whose common features are the same: they
/// differ in little but the addresses and constants they hold.
fn twins(par: &Par, lists: &[Vec<u32>], count: impl Fn(u32) -> u32 + Sync) -> Vec<Option<u32>> {
    let keys: Vec<Option<(u64, u32)>> = par
        .iter(lists)
        .map(|list| {
            let common = list.iter().filter(|&&feature| count(feature) >= COMMON);
            let (sum, length) = common.fold((0u64, 0), |(sum, length), &feature| {
                (sum.rotate_left(5).wrapping_add(u64::from(feature)).wrapping_mul(0x9e37_79b9_7f4a_7c15), length + 1)
            });
            (length != 0).then_some((sum, length))
        })
        .collect();
    let mut first = FxHashMap::default();
    keys.into_iter()
        .enumerate()
        .map(|(index, key)| {
            let index = index as u32;
            let twin = *first.entry(key?).or_insert(index);
            (twin != index).then_some(twin)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{Utilities, utilities};
    use bald_test_support_par::par;

    /// `words` as little-endian bytes: a section with those features, among
    /// others at the offsets between.
    fn section(words: &[u32]) -> Vec<u8> {
        words.iter().flat_map(|word| word.to_le_bytes()).collect()
    }

    fn number(sections: &[Vec<u8>], pair: bool, next: &mut u32) -> Utilities {
        let sections: Vec<&[u8]> = sections.iter().map(Vec::as_slice).collect();
        par(|par| utilities(par, &sections, pair, next)).unwrap()
    }

    #[test]
    fn shared_features_get_one_number_and_lonely_or_universal_ones_none() {
        // Four-byte sections: one word, then its last three bytes.
        let sections = [*b"abcd", *b"abcd", *b"efgh", *b"ijkl", *b"mnop"].map(|word| word.to_vec());
        let mut next = 7;
        let numbered = number(&sections, false, &mut next);
        assert_eq!(numbered.lists[0], numbered.lists[1]);
        assert_eq!(numbered.lists[0].len(), 4);
        assert!(numbered.lists[2..].iter().all(Vec::is_empty));
        let mut used = numbered.lists[0].clone();
        used.sort_unstable();
        assert_eq!(used, [8, 9, 10, 11]);
        assert_eq!(next, 11);
        // The same word in more than half of the sections separates nothing.
        let mut next = 0;
        let universal = number(&vec![b"abcd".to_vec(); 5], false, &mut next);
        assert!(universal.lists.iter().all(Vec::is_empty));
        assert_eq!(next, 0);
    }

    #[test]
    fn sections_that_differ_only_in_rare_bytes_are_twins() {
        let family = |kind: u32, i: u32| section(&[kind, kind + 1, kind + 2, 0x8000_0000 | (i * 0x01_0203)]);
        let mut sections: Vec<_> = (0..16).map(|i| family(0x1122_3344 + i % 2 * 0x4455_6677, i)).collect();
        // Nothing common at all: no twins, though both have that in common.
        sections.push(section(&[0xdead_beef]));
        sections.push(section(&[0xcafe_f00d]));
        let numbered = number(&sections, true, &mut 0);
        for (i, twin) in numbered.twins.iter().enumerate().take(16) {
            assert_eq!(*twin, (i >= 2).then_some(i as u32 % 2), "section {i}");
            assert_eq!(numbered.lists[i].is_empty(), i >= 2, "section {i}");
        }
        assert_eq!(numbered.twins[16..], [None, None]);
        assert!(number(&sections, false, &mut 0).twins.iter().all(Option::is_none));
    }
}
