#![forbid(unsafe_code)]

//! GNU offsets are decoded first; native cached rows can certify names later.
pub mod catalog;
mod index_offsets;
pub mod insertion;
use bald_failure::Failure;
use rustc_hash::FxHashMap;
use std::ops::Range;
type Members<'a> = FxHashMap<usize, Vec<&'a [u8]>>;
pub struct Index<'a> {
    data: &'a [u8],
    bytes: &'a [u8],
    wide: bool,
    runs: Vec<(usize, Range<usize>)>,
    monotonic: bool,
    /// Built in parallel for a large table, so overlapping first readers
    /// may each build it rather than wait inside a worker.
    names: bald_par::RaceOnce<Option<Members<'a>>>,
}
impl<'a> Index<'a> {
    /// Public callers retain eager malformed-name rejection.
    pub fn parse(par: &bald_par::Par, data: &'a [u8], wide: bool) -> Option<Self> {
        let index = Self::deferred(data, wide)?;
        index.validate(par).ok()?;
        Some(index)
    }
    /// Archive expansion must certify every row or call validate before publish.
    pub fn deferred(data: &'a [u8], wide: bool) -> Option<Self> {
        if wide { Self::parse_words::<8>(data) } else { Self::parse_words::<4>(data) }
    }
    fn parse_words<const WIDTH: usize>(data: &'a [u8]) -> Option<Self> {
        let word = |bytes: &[u8]| -> Option<usize> {
            if WIDTH == 4 {
                Some(u32::from_be_bytes(bytes.try_into().ok()?) as usize)
            } else {
                usize::try_from(u64::from_be_bytes(bytes.try_into().ok()?)).ok()
            }
        };
        let count = word(data.get(..WIDTH)?)?;
        let start = count.checked_add(1)?.checked_mul(WIDTH)?;
        let offsets = data.get(WIDTH..start)?;
        let bytes = data.get(start..)?;
        let mut runs: Vec<(usize, Range<usize>)> = Vec::new();
        let mut monotonic = true;
        let mut slot = 0;
        while slot < count {
            let first = slot;
            let offset = word(&offsets[slot * WIDTH..(slot + 1) * WIDTH])?;
            if let Some((last, _)) = runs.last() {
                monotonic &= offset > *last;
            }
            slot = crate::index_offsets::end::<WIDTH>(offsets, first);
            runs.push((offset, first..slot));
        }
        Some(Self { data, bytes, wide: WIDTH == 8, runs, monotonic, names: bald_par::RaceOnce::new() })
    }
    pub fn groups(&self) -> Option<&[(usize, Range<usize>)]> {
        self.monotonic.then_some(&self.runs)
    }
    pub fn bytes(&self) -> &'a [u8] {
        self.bytes
    }
    pub fn is_empty(&self, par: &bald_par::Par, offset: usize) -> bool {
        if self.monotonic {
            return self.runs.binary_search_by_key(&offset, |(offset, _)| *offset).is_err();
        }
        self.table(par).is_none_or(|members| !members.contains_key(&offset))
    }
    fn table(&self, par: &bald_par::Par) -> Option<&Members<'a>> {
        if let Some(members) = self.names.get() {
            return members.as_ref();
        }
        self.names
            .get_or_init(par, |par| {
                let (names, _) = crate::insertion::gnu(par, self.data, self.wide)?;
                let mut members: Members<'a> = FxHashMap::default();
                for (offset, rows) in &self.runs {
                    members.entry(*offset).or_default().extend_from_slice(&names[rows.clone()]);
                }
                Some(members)
            })
            .as_ref()
    }
    pub fn validate(&self, par: &bald_par::Par) -> Result<(), Failure> {
        self.table(par).map(|_| ()).ok_or(Failure::Malformed)
    }
    pub fn names(&self, par: &bald_par::Par, offset: usize) -> &[&'a [u8]] {
        self.table(par).and_then(|members| members.get(&offset)).map_or(&[], Vec::as_slice)
    }
    /// Compatibility accessor; ordinary expansion never materializes names.
    pub fn raw_names(&self, par: &bald_par::Par, offset: usize) -> Option<(&'a [u8], usize)> {
        let runs = self.groups()?;
        if runs.binary_search_by_key(&offset, |(offset, _)| *offset).is_err() {
            return Some((&[], 0));
        }
        let names = self.names(par, offset);
        let first = names.first()?;
        let last = names.last()?;
        let start = first.as_ptr() as usize - self.data.as_ptr() as usize;
        let end = last.as_ptr() as usize + last.len() + 1 - self.data.as_ptr() as usize;
        Some((self.data.get(start..end)?, names.len()))
    }
}

#[cfg(test)]
mod tests {
    use super::Index;
    #[test]
    fn deferred_syntax_requires_completion_while_public_parse_stays_eager() {
        for wide in [false, true] {
            let mut data = Vec::new();
            for word in [1u64, 64] {
                if wide {
                    data.extend(word.to_be_bytes());
                } else {
                    data.extend((word as u32).to_be_bytes());
                }
            }
            data.extend(b"unterminated");
            assert!(bald_test_support_par::par(|par| Index::parse(par, &data, wide)).is_none());
            let pending = Index::deferred(&data, wide).unwrap();
            assert!(!bald_test_support_par::par(|par| pending.is_empty(par, 64)));
            assert!(bald_test_support_par::par(|par| pending.validate(par)).is_err());
        }
    }
}
