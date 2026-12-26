use anyhow::Result;
use bald_archive_extract::Frontier;
use bald_pe_extract_fresh::Fresh;
use bald_pe_extract_queue::{Load, Loaded, Outcome, Walk, outcome_differs, walk_with_optional};
use bald_pe_extract_steps::{Parsed, Step, whole_imports};
use bald_pe_extract_types::ArchiveSymbols;
use bald_pe_library_index::LibraryIndex;
use std::sync::Arc;

type Member = (usize, u64);

const NAMES: usize = 40_000 * SPREAD;
/// Only every so many IDs are used: workers divide the names by ID.
const SPREAD: usize = 6;
const LIBRARIES: usize = 6;
const MEMBERS: usize = 3_000;

struct Random(u32);

impl Random {
    fn below(&mut self, below: usize) -> usize {
        self.0 = self.0.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        (self.0 >> 16) as usize % below
    }
    fn names(&mut self, count: usize) -> Vec<usize> {
        (0..count).map(|_| (self.below(1 << 15) * 7 + self.below(7)) * SPREAD % NAMES).collect()
    }
}

/// Loads members from a table, and, unless `alone`, runs of those ready.
struct Table<'t> {
    parsed: &'t [Vec<Arc<Parsed>>],
    ready: &'t [Vec<bool>],
    /// What each member adds to the walk after its first load.
    fresh: Vec<Vec<Fresh>>,
    alone: bool,
    loads: Vec<Member>,
    runs: usize,
}

impl Table<'_> {
    fn loaded(&mut self, (slot, at): Member) -> Loaded {
        self.loads.push((slot, at));
        let fresh = at.is_multiple_of(3).then(|| self.fresh[slot][at as usize].clone());
        Loaded { parsed: self.parsed[slot][at as usize].clone(), fresh }
    }
}

impl Load for &mut Table<'_> {
    type Loaded = Loaded;

    fn load(&mut self, member: Member, _: &usize, frontier: &Frontier<'_>) -> Result<Loaded> {
        if self.fresh.is_empty() {
            let fresh = |parsed: &Arc<Parsed>| Fresh::after(frontier, &parsed.symbols);
            self.fresh = self.parsed.iter().map(|parsed| parsed.iter().map(fresh).collect()).collect();
        }
        Ok(self.loaded(member))
    }

    fn load_run(&mut self, members: &[(Member, usize)], stop: bool) -> Vec<Loaded> {
        let ready = |&&((slot, at), _): &&(Member, usize)| {
            let parsed = &self.parsed[slot][at as usize];
            let halts = !parsed.anti_dependencies.is_empty() || stop && parsed.requests_unloaded;
            self.ready[slot][at as usize] && !halts && !self.fresh.is_empty() && !self.alone
        };
        let count = members.iter().take_while(ready).count();
        self.runs += usize::from(count > 0);
        members[..count].iter().map(|&(member, _)| self.loaded(member)).collect()
    }
}

/// Taking many members, or command-line objects, together selects what
/// taking them one after another does, in the same order.
#[test]
fn members_taken_together_select_what_they_do_one_by_one() {
    let (mut runs, mut suspects, mut stopped) = (0, 0, 0);
    for seed in 0..24 {
        let mut random = Random(seed);
        // Rare kinds of member keep some runs short: not in every link.
        let (rare, unready) = (seed.is_multiple_of(3), seed.is_multiple_of(4));
        let mut parsed = Vec::new();
        let mut indexes = Vec::new();
        for slot in 0..LIBRARIES {
            let (mut members, mut entries) = (Vec::new(), Vec::new());
            for at in 0..MEMBERS {
                let defined = random.names(3);
                entries.extend(defined.iter().map(|&id| (id, (slot, at as u64))));
                // The index may name what the member does not define.
                if random.below(10) == 0 {
                    entries.push((random.names(1)[0], (slot, at as u64)));
                }
                let references = random.below(6);
                let undefined = random.names(references);
                let symbols = ArchiveSymbols { defined, undefined, ..Default::default() };
                if random.below(5) == 0 {
                    _ = symbols.weak_ids.set(random.names(2));
                }
                let alternate = |random: &mut Random| {
                    let [from, to] = [random.names(1)[0], random.names(1)[0]];
                    (format!("{from}").into_bytes().into(), from, to)
                };
                members.push(Arc::new(Parsed {
                    symbols: Arc::new(symbols),
                    libraries: if random.below(200) == 0 { vec![random.below(LIBRARIES)] } else { Vec::new() },
                    alternates: if random.below(20) == 0 { vec![alternate(&mut random)] } else { Vec::new() },
                    anti_dependencies: if rare && random.below(900) == 0 { random.names(1) } else { Vec::new() },
                    requests_unloaded: random.below(500) == 0,
                    suppresses: if random.below(2_000) == 0 { vec![random.below(LIBRARIES)] } else { Vec::new() },
                }));
            }
            parsed.push(members);
            indexes.push(LibraryIndex { entries, ..Default::default() });
        }
        let ready: Vec<Vec<bool>> =
            parsed.iter().map(|members| members.iter().map(|_| !unready || random.below(300) != 0).collect()).collect();
        // Some links' members bring names of their own.
        let symbol_count = if seed.is_multiple_of(5) { NAMES / 2 } else { NAMES };
        let known = |names: Vec<usize>| names.into_iter().map(|id| id % symbol_count).collect();
        let objects: Vec<Parsed> = (0..600)
            .map(|_| Parsed {
                symbols: Arc::new(ArchiveSymbols {
                    defined: known(random.names(4)),
                    undefined: known(random.names(230)),
                    ..Default::default()
                }),
                libraries: if random.below(100) == 0 { vec![random.below(LIBRARIES)] } else { Vec::new() },
                ..Default::default()
            })
            .collect();
        let imports = whole_imports(&[(9, 5), (9, 6)]);
        let steps: Vec<Step<'_>> = (objects[..300].iter().map(Step::Object))
            .chain([Step::Library(0), Step::Imports(&imports[0].1), Step::Library(1)])
            .chain(objects[300..].iter().map(Step::Object))
            .collect();
        let banned = (0..300).map(|_| ((random.below(LIBRARIES), random.below(MEMBERS) as u64), random.names(1)[0]));
        let banned = banned.chain(indexes[0].entries.iter().step_by(97).map(|&(id, member)| (member, id))).collect();
        let late_exports = if seed.is_multiple_of(2) {
            (0..50).map(|_| ((random.below(LIBRARIES), random.below(MEMBERS) as u64), random.names(2))).collect()
        } else {
            Default::default()
        };
        let (stage_two, optional) = (random.names(20), random.names(20));
        let mut walked = |threads: usize, alone: bool| -> (Outcome, Option<Member>, Vec<Member>) {
            let plan = Walk {
                symbol_count,
                defined: vec![1, 2],
                command_line: steps.clone(),
                deferred_libraries: &[2, 3],
                stage_two: &stage_two,
                fallbacks: true,
                banned: &banned,
                late_exports: &late_exports,
            };
            let mut table =
                Table { parsed: &parsed, ready: &ready, fresh: Vec::new(), alone, loads: Vec::new(), runs: 0 };
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            let (outcome, checkpoint) = bald_test_support_par::install(&pool, |par| {
                let lookups = (|slot: usize| indexes.get(slot), |_, _| &b""[..]);
                walk_with_optional(par, plan, &optional, lookups, &mut table, None, None)
            })
            .unwrap();
            runs += table.runs;
            (outcome, checkpoint.map(|checkpoint| checkpoint.member()), table.loads)
        };
        let alone = walked(1, true);
        for threads in [2, 7] {
            let together = walked(threads, false);
            assert_eq!(outcome_differs(&alone.0, &together.0), Vec::<&str>::new(), "seed {seed}");
            assert!(alone.1 == together.1, "seed {seed}: another checkpoint");
            assert!(alone.2 == together.2, "seed {seed}: other loads");
        }
        assert!(alone.2.len() > 2_000, "seed {seed}: {} loads", alone.2.len());
        suspects += alone.0.suspects.len();
        stopped += usize::from(alone.1.is_some());
    }
    assert!(runs > 100 && suspects > 10 && stopped > 10, "{runs} runs, {suspects} suspects, {stopped} checkpoints");
}
