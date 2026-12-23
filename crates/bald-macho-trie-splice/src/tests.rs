use super::{Change, EXPORT_ROOT_SLOT, slotted, splice};
use bald_macho_dyld::{Export, ExportKind, encode_exports_slotted};
use std::collections::BTreeMap;

fn terminal(addr: u64) -> Vec<u8> {
    bald_macho_trie_node::terminal_bytes(0, addr)
}

fn encode(names: &BTreeMap<Vec<u8>, u64>) -> Vec<u8> {
    let exports = names
        .iter()
        .map(|(name, &addr)| Export { name, addr, weak: false, kind: ExportKind::Regular, reexport: None })
        .collect();
    bald_test_support_par::par(|par| encode_exports_slotted(par, exports))
}

/// Every exported name and its terminal, walking from the root.
fn decode(trie: &[u8]) -> BTreeMap<Vec<u8>, Vec<u8>> {
    fn walk(trie: &[u8], at: usize, prefix: &mut Vec<u8>, out: &mut BTreeMap<Vec<u8>, Vec<u8>>) {
        let node = super::parse(trie, at).expect("node");
        if let Some(terminal) = node.terminal {
            out.insert(prefix.clone(), terminal);
        }
        for (label, child) in node.edges {
            let super::Child::Old(child) = child else { unreachable!() };
            let len = prefix.len();
            prefix.extend_from_slice(&label);
            walk(trie, child, prefix, out);
            prefix.truncate(len);
        }
    }
    let mut out = BTreeMap::new();
    walk(trie, 0, &mut Vec::new(), &mut out);
    out
}

/// A small xorshift, so the test needs no crate.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn name(&mut self) -> Vec<u8> {
        let len = 1 + self.next() % 12;
        (0..len).map(|_| b"_abcZ$"[(self.next() % 6) as usize]).collect()
    }
}

#[test]
fn spliced_tries_export_what_whole_ones_do() {
    let (mut spliced_count, mut whole) = (0, 0);
    for seed in 1..200u64 {
        let mut rng = Rng(seed * 0x9e37_79b9_7f4a_7c15);
        let mut names: BTreeMap<Vec<u8>, u64> =
            (0..1 + rng.next() % 300).map(|_| (rng.name(), rng.next() % 100_000)).collect();
        let mut trie = encode(&names);
        let (encoded, used) = slotted(&trie).expect("slotted");
        assert_eq!((encoded, used.next_multiple_of(8)), (used, trie.len()), "seed {seed}");
        // The room a link-edit stream keeps after it.
        trie.resize(trie.len() + 64, 0);
        for _round in 0..4 {
            let mut changes: BTreeMap<Vec<u8>, Option<Vec<u8>>> = BTreeMap::new();
            for _ in 0..1 + rng.next() % 20 {
                let existing = names.keys().nth((rng.next() as usize) % names.len().max(1)).cloned();
                match (rng.next() % 3, existing) {
                    (0, Some(name)) => {
                        changes.insert(name, None);
                    }
                    (1, Some(name)) => {
                        changes.insert(name, Some(terminal(rng.next() % 1_000_000)));
                    }
                    _ => {
                        changes.insert(rng.name(), Some(terminal(rng.next() % 1_000_000)));
                    }
                }
            }
            let list: Vec<Change<'_>> = changes.iter().map(|(name, t)| (name.as_slice(), t.as_deref())).collect();
            let Some(spliced) = splice(&trie, &list) else {
                // Outgrown: encode whole, as the linker does.
                for (name, t) in &changes {
                    match t {
                        Some(t) => names
                            .insert(name.clone(), t[1..].iter().rev().fold(0, |v, b| (v << 7) | u64::from(b & 0x7f))),
                        None => names.remove(name),
                    };
                }
                trie = encode(&names);
                whole += 1;
                continue;
            };
            let mut expected = decode(&trie);
            for (name, t) in &changes {
                match t {
                    Some(t) => {
                        expected.insert(name.clone(), t.clone());
                        names.insert(name.clone(), t[1..].iter().rev().fold(0, |v, b| (v << 7) | u64::from(b & 0x7f)));
                    }
                    None => {
                        expected.remove(name);
                        names.remove(name);
                    }
                }
            }
            assert_eq!(decode(&spliced), expected, "seed {seed}");
            assert!(slotted(&spliced).is_some(), "seed {seed}");
            assert_eq!(slotted(&spliced).map(|(_, used)| used), Some(spliced.len()), "seed {seed}");
            trie = spliced;
            trie.resize(trie.len() + 64, 0);
            spliced_count += 1;
        }
    }
    assert!(spliced_count > 10 * whole, "{spliced_count} spliced, {whole} encoded whole");
}

#[test]
fn whole_tries_too_small_for_a_slot_are_not_slotted() {
    assert_eq!(slotted(&[]), None);
    let unslotted = bald_test_support_par::par(|par| {
        bald_macho_dyld::encode_exports(
            par,
            vec![Export { name: b"_main", addr: 0x1000, weak: false, kind: ExportKind::Regular, reexport: None }],
        )
    });
    assert_eq!(slotted(&unslotted), None);
    let trie = encode(&BTreeMap::from([(b"_main".to_vec(), 0x1000)]));
    assert!(trie.len() >= EXPORT_ROOT_SLOT);
    assert_eq!(splice(&trie, &[(b"_main", None)]).map(|t| decode(&t).len()), Some(0));
}
