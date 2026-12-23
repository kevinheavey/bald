/// Searches before the names are worth sorting.
const UNSORTED: u32 = 8;

/// Some of a list's names, to find the first in the list that starts with a
/// prefix. `name` is each name by its position in the list.
pub struct Prefixes {
    positions: Vec<u32>,
    searches: u32,
}

impl Prefixes {
    pub fn new(positions: impl Iterator<Item = usize>) -> Self {
        let positions = positions.map(|at| u32::try_from(at).expect("fewer than 2^32 names")).collect();
        Self { positions, searches: 0 }
    }

    pub fn first<'a>(&mut self, prefix: &[u8], name: impl Fn(usize) -> &'a [u8]) -> Option<usize> {
        let name = |at: u32| name(at as usize);
        self.searches = self.searches.saturating_add(1);
        if self.searches <= UNSORTED {
            let matches = self.positions.iter().copied().filter(|&at| name(at).starts_with(prefix));
            return matches.min().map(|at| at as usize);
        }
        if self.searches == UNSORTED + 1 {
            self.positions.sort_unstable_by(|&a, &b| name(a).cmp(name(b)).then(a.cmp(&b)));
            self.positions.dedup_by(|later, first| name(*later) == name(*first));
        }
        let start = self.positions.partition_point(|&at| name(at) < prefix);
        let matches = self.positions[start..].iter().copied().take_while(|&at| name(at).starts_with(prefix));
        matches.min().map(|at| at as usize)
    }
}

#[cfg(test)]
mod tests {
    use super::Prefixes;

    #[test]
    fn the_first_name_of_a_prefix_is_the_same_sorted_or_not() {
        let names: Vec<Vec<u8>> = (0..600u32)
            .map(|i| {
                let mut state = i.wrapping_mul(0x9e37_79b9) ^ 0x5bd1;
                (0..state % 5)
                    .map(|_| {
                        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
                        [b'@', b'_', b'a', 0xff][(state >> 16) as usize % 4]
                    })
                    .collect()
            })
            .collect();
        let listed = |at: usize| at % 7 != 3;
        let mut prefixes = Prefixes::new((0..names.len()).rev().filter(|&at| listed(at)));
        for _ in 0..2 {
            for prefix in &names {
                let first = (0..names.len()).find(|&at| listed(at) && names[at].starts_with(prefix));
                assert_eq!(prefixes.first(prefix, |at| &names[at]), first, "{prefix:?}");
            }
        }
        assert_eq!(prefixes.first(b"b", |at| &names[at]), None);
        assert_eq!(Prefixes::new(0..0).first(b"", |_| b""), None);
    }

    #[test]
    fn many_prefixes_of_many_names() {
        let names: Vec<Vec<u8>> = (0..200_000).map(|i| format!("_f{i}@8").into_bytes()).collect();
        let mut prefixes = Prefixes::new(0..names.len());
        for (at, name) in names.iter().enumerate() {
            assert_eq!(prefixes.first(&name[..name.len() - 1], |at| &names[at]), Some(at));
        }
    }
}
