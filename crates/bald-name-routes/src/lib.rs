//! A handful of exact names, matched against globals by their parse-time
//! length and route sample before any name is read.
//!
//! Scans for a few `--wrap` spellings visit millions of globals; reading each
//! name is a string-table cache miss, while `GsymMeta` rows stream.

// Ten bits of the sample select a bit in 128 bytes shared by the scan.
const WORDS: usize = 16;

#[inline]
fn word(route: u64) -> usize {
    (route >> 6) as usize % WORDS
}

pub struct Routes {
    /// Sorted by `(length, route, name)`, stably, so equal names keep their order.
    rows: Vec<(u32, u64, Box<[u8]>, usize)>,
    lengths: u64,
    samples: [u64; WORDS],
}

impl Routes {
    /// Each name with the value `find` returns for it.
    pub fn new<'n>(names: impl IntoIterator<Item = (&'n [u8], usize)>) -> Self {
        let mut rows: Vec<_> = (names.into_iter())
            .map(|(name, value)| (name.len() as u32, bald_input_name::name_bytes_hash(name), name.into(), value))
            .collect();
        // `--wrap` can name tens of thousands of symbols: keep lookups logarithmic.
        rows.sort_by(|a, b| (a.0, a.1, &a.2).cmp(&(b.0, b.1, &b.2)));
        let lengths = rows.iter().fold(0u64, |mask, &(len, ..)| mask | 1u64.wrapping_shl(len));
        let mut samples = [0; WORDS];
        for &(_, h, ..) in &rows {
            samples[word(h)] |= 1u64.wrapping_shl(h as u32);
        }
        Self { rows, lengths, samples }
    }

    // Shifts wrap, so a long name shares a length bit with shorter
    // names. Either filter can let a miss through to the sorted rows.
    #[inline]
    fn possible(&self, len: u32, route: u64) -> bool {
        self.lengths & 1u64.wrapping_shl(len) != 0 && self.samples[word(route)] & 1u64.wrapping_shl(route as u32) != 0
    }

    /// Whether some name has length `len` and route sample `route`: a
    /// candidate the caller confirms by name.
    #[inline]
    pub fn sampled(&self, len: u32, route: u64) -> bool {
        self.possible(len, route) && self.first(len, route).is_some()
    }

    /// The first row with this sample, including when several names share it.
    fn first(&self, len: u32, route: u64) -> Option<usize> {
        let start = self.rows.partition_point(|&(n, h, ..)| (n, h) < (len, route));
        let &(n, h, ..) = self.rows.get(start)?;
        ((n, h) == (len, route)).then_some(start)
    }

    /// The value of the name with length `len` and route sample `route`,
    /// confirmed against `name`, which is read only for a sampled match.
    #[inline]
    pub fn find<'a>(&self, len: u32, route: u64, name: impl FnOnce() -> &'a [u8]) -> Option<usize> {
        if !self.possible(len, route) {
            return None;
        }
        let start = self.first(len, route)?;
        let name = name();
        let first = &self.rows[start];
        if first.2.as_ref() == name {
            return Some(first.3);
        }
        let rest = &self.rows[start + 1..];
        if rest.first().is_none_or(|r| (r.0, r.1) != (len, route)) {
            return None;
        }
        // Long families can share a sample. Scan short runs, then use a
        // lower bound for longer ones to keep the first equal spelling.
        if rest.len() < 16 {
            let end = rest.partition_point(|r| (r.0, r.1) == (len, route));
            return rest[..end].iter().find(|r| r.2.as_ref() == name).map(|r| r.3);
        }
        // Rows with the same sample form a prefix of rest.
        let pos = rest.partition_point(|r| (r.0, r.1) == (len, route) && r.2.as_ref() < name);
        let row = rest.get(pos)?;
        ((row.0, row.1) == (len, route) && row.2.as_ref() == name).then_some(row.3)
    }
}

#[cfg(test)]
mod tests {
    use super::Routes;

    #[test]
    fn finds_exact_names_only() {
        let long = [b'x'; 80];
        let routes = Routes::new([(b"malloc".as_slice(), 3), (b"__real_free".as_slice(), 7), (long.as_slice(), 9)]);
        let find = |name: &[u8]| routes.find(name.len() as u32, bald_input_name::name_bytes_hash(name), || name);
        assert_eq!(find(b"malloc"), Some(3));
        assert_eq!(find(b"__real_free"), Some(7));
        assert_eq!(find(&long), Some(9));
        assert_eq!(find(b"mallod"), None);
        assert_eq!(find(b"free"), None);
        assert!(routes.sampled(6, bald_input_name::name_bytes_hash(b"malloc")));
        assert!(!routes.sampled(6, bald_input_name::name_bytes_hash(b"mallod")));
        assert_eq!(routes.find(6, bald_input_name::name_bytes_hash(b"malloc"), || b"mallod"), None);
    }

    #[test]
    fn a_matching_filter_bit_does_not_read_an_unrelated_name() {
        let name = [b'x'; 65];
        let h = bald_input_name::name_bytes_hash(&name);
        let routes = Routes::new([(name.as_slice(), 5)]);
        for (len, route) in [(1, h), (65, h ^ 1024)] {
            assert!(routes.possible(len, route));
            assert!(!routes.sampled(len, route));
            assert_eq!(routes.find(len, route, || panic!("no row has this length and sample")), None);
        }
        assert_eq!(routes.find(65, h, || &name), Some(5));
    }

    #[test]
    fn equal_samples_keep_the_first_value_of_each_spelling() {
        fn spelling(i: usize) -> [u8; 80] {
            let mut s = [b'a'; 80];
            s[12..20].copy_from_slice(format!("{i:08x}").as_bytes());
            s
        }
        let h = bald_input_name::name_bytes_hash(&spelling(0));
        for count in [0, 1, 15, 16, 4096] {
            let names: Vec<_> = (0..count).rev().map(|i| spelling(2 * i)).collect();
            let rows = names.iter().enumerate().map(|(i, n)| (n.as_slice(), i));
            let extra = names.get(count / 2).map(|n| (n.as_slice(), count));
            let routes = Routes::new(rows.chain(extra));
            assert_eq!(routes.sampled(80, h), count != 0);
            for (i, n) in names.iter().enumerate() {
                assert_eq!(bald_input_name::name_bytes_hash(n), h);
                assert_eq!(routes.find(80, h, || n), Some(i));
                let absent = spelling(2 * i + 1);
                assert_eq!(bald_input_name::name_bytes_hash(&absent), h);
                assert_eq!(routes.find(80, h, || &absent), None);
            }
        }
    }
}
