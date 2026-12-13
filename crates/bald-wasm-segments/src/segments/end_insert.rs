// Check the map one arbitrary key at a time. The constructor performs
// three writes before the first read, ignoring the return values. Record
// all three pairs, then apply the matching writes in order to a real
// tree. Every lookup is checked to be at that same key.
pub(super) struct BTreeMap<K, V> {
    pub(super) probe: K,
    pub(super) pairs: [Option<(K, V)>; 3],
    tree: std::collections::BTreeMap<K, V>,
}

impl BTreeMap<u64, usize> {
    #[cfg(kani)]
    pub(super) fn new() -> Self {
        Self::at(kani::any())
    }
    fn at(probe: u64) -> Self {
        Self { probe, pairs: [None; 3], tree: std::collections::BTreeMap::new() }
    }
    pub(super) fn insert(&mut self, key: u64, value: usize) {
        let pair = Some((key, value));
        match self.pairs {
            [None, None, None] => self.pairs[0] = pair,
            [Some(_), None, None] => self.pairs[1] = pair,
            [Some(a), Some(b), None] => {
                self.pairs[2] = pair;
                let mut matching = [a, b, (key, value)].into_iter().filter(|pair| pair.0 == self.probe);
                if let Some((k, v)) = matching.next() {
                    self.tree.insert(k, v);
                    for (k, v) in matching {
                        let old = self.tree.get_mut(&k).unwrap();
                        let _ = std::mem::replace(old, v);
                    }
                }
            }
            _ => panic!("exactly three insertions"),
        }
    }
    pub(super) fn get(&self, key: &u64) -> Option<&usize> {
        assert!(self.pairs[2].is_some());
        assert!(*key == self.probe);
        self.tree.get(key)
    }
}

#[test]
fn all_three_label_patterns_match_standard_insertion() {
    let keys = [0u64, 1, 2, 3, 5, u64::MAX];
    for a in keys {
        for b in keys {
            for c in keys {
                for x in keys {
                    let mut standard = std::collections::BTreeMap::new();
                    let mut checked = BTreeMap::at(x);
                    for (i, key) in [a, b, c].into_iter().enumerate() {
                        standard.insert(key, i);
                        checked.insert(key, i);
                    }
                    assert_eq!(checked.get(&x), standard.get(&x));
                }
            }
        }
    }
}

#[test]
fn production_index_matches_all_three_segment_layouts() {
    for (layout, overlap) in
        [([(1, 2), (0, 3), (2, 0)], true), ([(0, 2), (2, 3), (5, 0)], false), ([(0, 1), (1, 0), (3, 1)], false)]
    {
        let segments = layout.map(|(address, size)| super::Output {
            name: String::new(),
            runtime: crate::runtime::Segment { address, size, tls: false, index: None },
            bytes: std::borrow::Cow::Borrowed(&[]),
        });
        let index = super::AddressIndex::new(&segments);
        assert_eq!(index.overlap, overlap);
        for x in (0..=6).chain([u64::MAX]) {
            let owner = layout.iter().position(|&(start, size)| start <= x && x < start + u64::from(size));
            let end = layout.iter().rposition(|&(start, size)| start + u64::from(size) == x);
            assert_eq!(index.ends.get(&x).copied(), end);
            assert_eq!(index.containing(x), owner);
            assert_eq!(index.containing_or_end(x), owner.or(end));
        }
    }
}
