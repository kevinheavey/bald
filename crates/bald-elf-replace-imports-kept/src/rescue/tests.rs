// f9 in the edited object used to reach f12 in b.o. The recorded
// path is broken. A surviving f4 in a.o might still call f12. Both
// functions can have the same section index, but different owners.
use super::{Questions, walk};
const A: u32 = 1;
const B: u32 = 2;

#[test]
fn the_mapped_parent_chain_recovers_only_live_inter_object_calls() {
    use super::{Facts, Inputs};
    use bald_elf_replace_reach::{Reach, write};
    use bald_gc_edges::parent::ParentWord;
    use rustc_hash::{FxHashMap, FxHashSet};

    fn owner(key: &str) -> u32 {
        match key {
            "a" => A,
            "b" => B,
            _ => u32::MAX,
        }
    }

    fn naming(name: &[u8]) -> &'static [&'static str] {
        // An unrecorded candidate must not hide the surviving caller.
        if name == b"f12" { &["unrecorded", "a"] } else { &["b"] }
    }

    const EDITED: u32 = 3;
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("out");
    for bits in 0..16 {
        let bit = |mask: i32| bits & mask != 0;
        let (calls, rooted, local, cycle) = (bit(1), bit(2), bit(4), bit(8));
        let f4 = if rooted { ParentWord::ROOT } else { ParentWord::section(0) };
        let parents = [ParentWord::ROOT, f4, ParentWord::ROOT, ParentWord::section(0)];
        write(&cache, [1; 16], &[EDITED, A, B], &[0, 1, 3, 4], &parents);
        let reach = Reach::read(&cache, &[1; 16]).unwrap();
        let changed = |who| who == EDITED;
        assert!(reach.holds(B, 0, &|_| false));
        assert!(!reach.holds(B, 0, &changed));
        let load = |key: &str| {
            let mut facts =
                Facts { defines: Default::default(), referred: Default::default(), naming: Default::default() };
            if key == "a" {
                facts.defines.insert(0, vec![b"f4".to_vec()]);
                if calls {
                    facts.naming.insert(b"f12".to_vec(), vec![0]);
                }
                if local {
                    facts.referred.insert(0, vec![1]);
                }
            } else {
                assert_eq!(key, "b");
                facts.defines.insert(0, vec![b"f12".to_vec()]);
                if cycle {
                    facts.naming.insert(b"f4".to_vec(), vec![0]);
                }
            }
            Some(facts)
        };
        let rescue = |who, section| {
            let mut facts = FxHashMap::default();
            let mut seen = FxHashSet::default();
            walk(
                ("b", who, section),
                &mut Inputs { facts: &mut facts, load },
                &Questions {
                    used: |_: &[u8]| false,
                    naming,
                    recorded: owner,
                    holds: |who, at| reach.holds(who, at, &changed),
                },
                |who, at| seen.insert((who, at)),
            )
            .unwrap()
        };
        let mut noted = Vec::new();
        let live = reach.holds_rescued(B, 0, (&changed, &rescue), &mut noted);
        assert_eq!(live, calls && (rooted || local));
        assert_eq!(live, reach.holds_rescued(B, 0, (&changed, &|_, _| panic!("not cached")), &mut noted));
    }
}

#[test]
fn cycles_leave_the_last_visit_available_but_cannot_buy_an_extra_one() {
    use super::{Facts, Inputs};
    use rustc_hash::{FxHashMap, FxHashSet};

    for last in [255, 256] {
        // Each section except the first has a back edge. LIFO processes
        // this duplicate before the fresh caller underneath it.
        let mut edges = Facts { defines: Default::default(), referred: Default::default(), naming: Default::default() };
        for at in 0..last {
            let mut callers = vec![at + 1];
            if at > 0 {
                callers.push(at - 1);
            }
            edges.referred.insert(at, callers);
        }
        edges.defines.insert(last, vec![b"root".to_vec()]);
        let mut facts = FxHashMap::default();
        facts.insert("a".to_owned(), Some(edges));
        let mut seen = FxHashSet::default();
        let mut duplicates = 0;
        let live = walk(
            ("a", A, 0),
            &mut Inputs { facts: &mut facts, load: |_: &str| -> Option<Facts> { panic!("already cached") } },
            &Questions {
                used: |name: &[u8]| name == b"root",
                naming: |_: &[u8]| -> &[&str] { &[] },
                recorded: |_: &str| panic!("all edges are local"),
                holds: |_, _| false,
            },
            |owner, at| {
                let fresh = seen.insert((owner, at));
                duplicates += usize::from(!fresh);
                fresh
            },
        );
        assert_eq!(live, if last == 255 { Ok(true) } else { Err(super::Incomplete) });
        assert_eq!(seen.len(), last + 1);
        assert_eq!(duplicates, last - 1);
    }
}

#[test]
fn missing_section_or_caller_facts_leave_the_search_incomplete() {
    use super::{Facts, Incomplete, Inputs};
    use rustc_hash::FxHashMap;
    for missing in ["a", "b"] {
        let load = |key: &str| {
            (key != missing).then(|| Facts {
                defines: [(0, vec![b"f12".to_vec()])].into_iter().collect(),
                referred: Default::default(),
                naming: Default::default(),
            })
        };
        let mut facts = FxHashMap::default();
        let result = walk(
            ("b", B, 0),
            &mut Inputs { facts: &mut facts, load },
            &Questions {
                used: |_: &[u8]| false,
                naming: |_: &[u8]| -> &[&str] { &["a"] },
                recorded: |_: &str| A,
                holds: |_, _| false,
            },
            |_, _| true,
        );
        assert_eq!(result, Err(Incomplete));
    }
}
