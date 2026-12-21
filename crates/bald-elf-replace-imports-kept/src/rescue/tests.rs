// f9 in the edited object used to reach f12 in b.o. The recorded
// path is broken. A surviving f4 in a.o might still call f12. Both
// functions can have the same section index, but different owners.
use super::walk;
const A: u32 = 1;
const B: u32 = 2;

// The only global definition in the symbolic graph, f12, is encoded
// by the single byte x. Both possible referrers have intact chains.
#[cfg(kani)]
struct Edges {
    calls: bool,
    second: bool,
    local: bool,
}

#[cfg(kani)]
impl super::References for Edges {
    fn local(&mut self, key: &str, at: usize) -> Option<(Vec<Vec<u8>>, &[usize])> {
        assert!(key == "b" && at == 0);
        Some((vec![vec![b'x']], if self.local { &[1] } else { &[] }))
    }

    fn callers(&mut self, key: &str, name: &[u8]) -> Option<&[usize]> {
        assert!(key == "a" && name == b"x");
        Some(if !self.calls {
            &[]
        } else if self.second {
            &[1]
        } else {
            &[0]
        })
    }
}

// The broken chain ends at f12. A live local section (b.o, 1) or the
// unchanged f4 (a.o, 0 or 1) can independently reach it. The name index
// gives a candidate object, whose owner or relocation may be absent.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(2)]
fn an_unchanged_caller_rescues_a_broken_chain() {
    let (calls, recorded, local, second) = kani::any();
    let mut edges = Edges { calls, second, local };
    let live = walk(
        ("b", B, 0),
        &mut edges,
        |_| false,
        |name| if name == b"x" { &["a"] } else { &[] },
        |key| if recorded && key == "a" { A } else { u32::MAX },
        |who, at| (who == A && at == usize::from(second)) || (who == B && at == 1),
        |who, at| {
            assert!(who == B && at == 0);
            true
        },
    )
    .unwrap();
    assert!(live == (local || (calls && recorded)));
    kani::cover!(live && calls && !local, "f4 still calls f12");
    kani::cover!(live && !local && second, "caller and callee have different section indices");
    kani::cover!(live && local && !calls, "direct local caller");
    kani::cover!(!live && calls, "unrecorded owner");
    kani::cover!(!live && !calls && recorded, "name without a call");
}

#[cfg(not(kani))]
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
                |_| false,
                naming,
                owner,
                |who, at| reach.holds(who, at, &changed),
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

#[cfg(not(kani))]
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
            |name| name == b"root",
            |_| &[],
            |_| panic!("all edges are local"),
            |_, _| false,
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

#[cfg(not(kani))]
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
            |_| false,
            |_| &["a"],
            |_| A,
            |_, _| false,
            |_, _| true,
        );
        assert_eq!(result, Err(Incomplete));
    }
}
