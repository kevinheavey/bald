//! Exhaustively check the finite-state recognizers, including every failure
//! edge. Every finite byte string follows a path in this product automaton.
use std::collections::{BTreeMap, HashMap, HashSet};

mod packed {
    // Compile the production transitions with the same generated table
    // artifact as the library. Keep the representation private to the crate.
    pub(super) mod trie {
        include!("../src/trie.rs");
    }
    use trie::Node;
    include!(concat!(env!("OUT_DIR"), "/schema.rs"));
    pub(super) fn tables() -> [&'static [Node]; 5] {
        [ELF, MACHO, MINGW, COFF, GNU]
    }
    #[test]
    fn native_name_tables_are_sorted() {
        assert!(
            PE_OPTIONS.windows(2).all(
                |w| PE_NAMES[w[0].0 as usize..][..w[0].1 as usize] < PE_NAMES[w[1].0 as usize..][..w[1].1 as usize]
            )
        );
        assert!(
            NATIVE.windows(2).all(|w| NATIVE_NAMES[w[0].0 as usize..][..w[0].1 as usize]
                < NATIVE_NAMES[w[1].0 as usize..][..w[1].1 as usize])
        );
    }
}

#[derive(Default)]
struct Prefix {
    children: BTreeMap<u8, usize>,
    exact: u8,
    joined: u8,
    equals: u8,
    count: usize,
}

fn verify(table: &[packed::trie::Node], sources: &[&str], coff: bool) {
    let mut model = vec![Prefix::default()];
    for (vocabulary, source) in sources.iter().enumerate() {
        let bit = 1 << vocabulary;
        for row in source.lines().filter(|row| !row.starts_with('#')) {
            let (kind, name) = row.split_once(' ').unwrap();
            let mut prefix = 0;
            for byte in name.bytes() {
                let new = model.len();
                prefix = *model[prefix].children.entry(byte).or_insert(new);
                if prefix == new {
                    model.push(Prefix::default());
                }
            }
            let state = &mut model[prefix];
            state.exact |= bit;
            let count = match kind {
                "0" | "2" => 0,
                "1" | "3" => 1,
                "6" => 2,
                "7" => 3,
                "8" => 4,
                _ => panic!("{row}"),
            };
            state.count = state.count.max(count);
            if matches!(kind, "2" | "3")
                && !(coff && !name.starts_with("--") && name.ends_with('=')
                    || (!coff || name.starts_with("--")) && name.ends_with(':'))
            {
                state.joined |= bit;
            }
            if matches!(kind, "1" | "3") && (!coff || name.starts_with("--")) {
                state.equals |= bit;
            }
        }
    }
    let mut pending = vec![(0, 0, String::new(), [None; 3])];
    let mut seen = HashMap::new();
    let mut slots = HashSet::new();
    while let Some((i, j, name, inherited)) = pending.pop() {
        if let Some(&old) = seen.get(&i) {
            assert_eq!(old, j);
            continue;
        }
        seen.insert(i, j);
        assert!(slots.insert(j), "distinct prefixes alias slot {j}");
        let state = &model[i];
        let node = table[j];
        assert_eq!(
            (node.2, node.3, node.4, usize::from(node.5)),
            (state.exact, state.joined, state.equals, state.count),
            "{name}"
        );
        assert_eq!(
            packed::trie::exact(table, name.bytes(), coff),
            (state.exact != 0).then_some((state.count, state.exact))
        );
        let result = |prefixes: [Option<bool>; 3], exact: u8| {
            let mut accepted = exact;
            let mut short = 0;
            for (i, prefix) in prefixes.into_iter().enumerate() {
                if let Some(is_short) = prefix {
                    accepted |= 1 << i;
                    if is_short && exact & (1 << i) == 0 {
                        short |= 1 << i;
                    }
                }
            }
            (accepted, short)
        };
        assert_eq!(packed::trie::lookup(table, &name, coff), result(inherited, state.exact), "{name}");
        // On a failed edge lookup returns immediately. One representative
        // per output class suffices after checking every raw destination.
        let mut failed = [false; 2];
        for byte in u8::MIN..=u8::MAX {
            let equals = name.starts_with("--") && byte == b'=';
            let mut prefixes = inherited;
            for (i, matched) in prefixes.iter_mut().enumerate() {
                if equals && state.equals & (1 << i) != 0 {
                    *matched = Some(false);
                } else if state.joined & (1 << i) != 0 {
                    *matched = Some(name.len() == 2);
                }
            }
            let canonical = if coff { byte.to_ascii_lowercase() } else { byte };
            let next = packed::trie::transition(table, j, node, byte, coff).map(|(slot, _)| slot);
            match (state.children.get(&canonical), next) {
                (Some(&child), Some(slot)) if byte == canonical => {
                    let mut extended = name.clone();
                    extended.push(char::from(byte));
                    pending.push((child, slot, extended, prefixes));
                }
                (Some(_), Some(slot)) => {
                    assert_eq!(Some(slot), packed::trie::transition(table, j, node, canonical, coff).map(|(s, _)| s))
                }
                (None, None) => {
                    if !failed[usize::from(equals)] {
                        let mut bad = name.clone();
                        bad.push(char::from(byte));
                        // Further input cannot revive a missing prefix.
                        for suffix in ["", "-m", ":é"] {
                            assert_eq!(
                                packed::trie::lookup(table, &format!("{bad}{suffix}"), coff),
                                result(prefixes, 0),
                                "{bad:?}"
                            );
                        }
                        failed[usize::from(equals)] = true;
                    }
                }
                _ => panic!("edge mismatch at {name:?} input byte {byte}"),
            }
        }
    }
    assert_eq!(seen.len(), model.len());
}

#[test]
fn every_packed_transition_matches_the_declarative_spelling_table() {
    let [elf, macho, mingw, coff, gnu] = packed::tables();
    let e = include_str!("../src/elf.txt");
    let m = include_str!("../src/macho.txt");
    let w = include_str!("../src/mingw.txt");
    verify(elf, &[e], false);
    verify(macho, &[m], false);
    verify(mingw, &[w], false);
    verify(coff, &[include_str!("../src/coff.txt")], true);
    verify(gnu, &[e, m, w], false);
}

use bald_driver_options::{Driver, Matched};
use packed::trie::lookup;

fn rows(source: &str) -> Vec<(&str, u8)> {
    source
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| {
            let (kind, name) = line.split_once(' ').unwrap();
            (name, kind.parse().unwrap())
        })
        .collect()
}

// The original prefix/arity matcher is intentionally independent of trie
// construction. Exercise the entire pinned vocabulary, not selected flags.
fn reference(rows: &[(&str, u8)], arg: &str, coff: bool) -> Option<Matched> {
    let exact = |token: &str| {
        rows.iter()
            .find(|(name, _)| if coff { name.eq_ignore_ascii_case(token) } else { *name == token })
            .map(|(_, kind)| *kind)
    };
    if exact(arg).is_some() {
        return Some(Matched { short_joined: false });
    }
    if let Some(at) = arg.find(if coff && !arg.starts_with("--") { ':' } else { '=' })
        && (exact(&arg[..=at]).is_some_and(|kind| matches!(kind, 2 | 3))
            || arg.starts_with("--") && exact(&arg[..at]).is_some_and(|kind| matches!(kind, 1 | 3)))
    {
        return Some(Matched { short_joined: false });
    }
    rows.iter()
        .filter(|(name, kind)| {
            matches!(kind, 2 | 3)
                && !name.ends_with(['=', ':'])
                && arg.get(..name.len()).is_some_and(
                    |head| {
                        if coff { name.eq_ignore_ascii_case(head) } else { *name == head }
                    },
                )
        })
        .max_by_key(|(name, _)| name.len())
        .map(|(name, _)| Matched { short_joined: name.len() == 2 && arg.len() > 2 })
}

#[test]
fn packed_tables_preserve_every_option_prefix_and_arity() {
    assert_eq!(std::mem::size_of::<packed::trie::Node>(), 8, "the trie must retain its packed size");
    let tables = [
        (Driver::Elf, rows(include_str!("../src/elf.txt"))),
        (Driver::Macho, rows(include_str!("../src/macho.txt"))),
        (Driver::Coff, rows(include_str!("../src/coff.txt"))),
        (Driver::Mingw, rows(include_str!("../src/mingw.txt"))),
    ];
    let [elf, macho, mingw, coff, gnu] = packed::tables();
    for ((driver, rows), table) in tables.iter().zip([elf, macho, coff, mingw]) {
        for &(name, _) in rows {
            let mut cases = vec![
                name.to_owned(),
                format!("{name}x"),
                format!("{name}=x"),
                format!("{name}:x"),
                format!("{name}é"),
                name.to_ascii_uppercase(),
                name.trim_end_matches(['=', ':']).to_owned(),
                format!("-{}", name.trim_start_matches('-')),
                format!("--{}", name.trim_start_matches('-')),
                name[..name.len().min(3)].to_owned(),
            ];
            if name.len() > 2 {
                let mut wrong = name.as_bytes().to_vec();
                wrong[2] = b'~';
                cases.push(String::from_utf8(wrong).unwrap());
            }
            for arg in cases {
                assert_eq!(
                    {
                        let (mask, short) = lookup(table, &arg, *driver == Driver::Coff);
                        (mask != 0).then_some(Matched { short_joined: short != 0 })
                    },
                    reference(rows, &arg, *driver == Driver::Coff),
                    "{driver:?}: {arg}"
                );
                let (mask, short) = lookup(gnu, &arg, false);
                for (bit, (_, rows)) in [1, 2, 4].into_iter().zip([&tables[0], &tables[1], &tables[3]]) {
                    let old = reference(rows, &arg, false);
                    assert_eq!(mask & bit != 0, old.is_some(), "union: {arg}");
                    assert_eq!(short & bit != 0, old.is_some_and(|m| m.short_joined), "joined union: {arg}");
                }
            }
        }
    }
}
