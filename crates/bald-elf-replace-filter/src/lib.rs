#![forbid(unsafe_code)]
//! Whether a value may be one of the few asked for, in a handful of
//! instructions. A re-placing patch looks for some names or addresses among
//! every one the link has, and nearly all are refused here, before the hash
//! of a name and the lookup that decide. What passes may still be another.

use bald_input_types::GsymMeta;
use rustc_hash::FxHashMap;

/// A bit for each value asked for, in a table of 4,096.
pub struct Filter([u64; 64]);

impl Filter {
    pub fn new(values: impl IntoIterator<Item = u64>) -> Self {
        let mut bits = [0; 64];
        for value in values {
            let slot = slot(value);
            bits[slot / 64] |= 1 << (slot % 64);
        }
        Self(bits)
    }

    /// False only for a value that was not given.
    #[inline]
    pub fn may_hold(&self, value: u64) -> bool {
        let slot = slot(value);
        self.0[slot / 64] >> (slot % 64) & 1 != 0
    }
}

/// The top bits of the product, which every bit of `value` reaches.
#[inline]
fn slot(value: u64) -> usize {
    (value.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 52) as usize
}

/// The names asked for of the cache's records, each by its length and two
/// hashes ([`GsymMeta`]), and what is to be known of each.
pub struct Wanted<V> {
    likely: Filter,
    names: FxHashMap<(u32, u64, u64), V>,
}

impl<V> Wanted<V> {
    pub fn new(names: impl IntoIterator<Item = ((u32, u64, u64), V)>) -> Self {
        let names: FxHashMap<_, V> = names.into_iter().collect();
        Self { likely: Filter::new(names.keys().map(|&(_, hash, _)| hash)), names }
    }

    #[inline]
    pub fn get(&self, meta: &GsymMeta) -> Option<&V> {
        if !self.likely.may_hold(meta.h) {
            return None;
        }
        self.names.get(&(meta.len, meta.h, meta.c))
    }
}

/// A [`Filter`] of names by their first sixteen bytes, for the names of a
/// string table, whose lengths it does not measure.
pub struct NameFilter(Filter);

impl NameFilter {
    pub fn new<'n>(names: impl IntoIterator<Item = &'n [u8]>) -> Self {
        Self(Filter::new(names.into_iter().map(|name| {
            let mut start = [0; 16];
            let len = name.len().min(16);
            start[..len].copy_from_slice(&name[..len]);
            key(&start)
        })))
    }

    /// False only for a name of `strings` that was not given. A name too
    /// near the table's end, or not in it, is for the caller to read.
    #[inline]
    pub fn may_hold(&self, strings: &[u8], at: u32) -> bool {
        let start = usize::try_from(at).ok().and_then(|at| strings.get(at..)?.first_chunk());
        start.is_none_or(|start| self.0.may_hold(key(start)))
    }
}

/// The bytes of a name that starts so, up to its NUL, in one word.
#[inline]
fn key(start: &[u8; 16]) -> u64 {
    let value = u128::from_le_bytes(*start);
    let (low, high) = (value as u64, (value >> 64) as u64);
    let (low, ended) = before_nul(low);
    let high = if ended { 0 } else { before_nul(high).0 };
    low ^ high.wrapping_mul(0xff51_afd7_ed55_8ccd)
}

/// `word` with what follows its first zero byte cleared, and whether it
/// has one. The lowest mark is of the first zero byte: a borrow marks
/// others only above it.
#[inline]
fn before_nul(word: u64) -> (u64, bool) {
    let marks = word.wrapping_sub(0x0101_0101_0101_0101) & !word & 0x8080_8080_8080_8080;
    let below = marks.isolate_lowest_one().wrapping_sub(1);
    (word & below, marks != 0)
}

#[cfg(test)]
mod tests {
    use super::{Filter, NameFilter};

    #[test]
    fn what_was_given_is_never_refused() {
        let values: Vec<u64> = (0..200).map(|i: u64| i.wrapping_mul(i) << (i % 40)).collect();
        let filter = Filter::new(values.iter().copied());
        assert!(values.iter().all(|&value| filter.may_hold(value)));
        assert!((0..10_000).filter(|&value| filter.may_hold(value * 24 + 7)).count() < 1_000);
        assert!(!Filter::new([]).may_hold(0));
    }

    #[test]
    fn a_name_is_told_by_its_bytes_before_the_nul() {
        // Every length around the two words, whatever follows the NUL.
        for len in 0..40 {
            let name: Vec<u8> = (0..len).map(|i| [1, 0x80, 0xff, b'a'][i % 4]).collect();
            let filter = NameFilter::new([name.as_slice()]);
            for after in [0, 1, 0x80, 0xff] {
                let mut strings = vec![0];
                strings.extend(&name);
                strings.push(0);
                strings.resize(strings.len() + 20, after);
                assert!(filter.may_hold(&strings, 1), "{len} {after}");
                // The same name at the very end of the table.
                assert!(filter.may_hold(&strings[..len + 2], 1), "{len} at the end");
            }
        }
        let filter = NameFilter::new([b"printf".as_slice(), b"_ZNSt6vectorIiE4sizeEv"]);
        let strings = b"\0sprintf\0printf_chk\0_ZNSt6localeC1Ev\0and more of the table";
        assert!(filter.may_hold(strings, 2));
        for other in [1, 9, 20] {
            assert!(!filter.may_hold(strings, other), "{other}");
        }
        // One that the table does not have is not refused.
        assert!(filter.may_hold(strings, 1 << 20));
    }
}
