//! Rounds over the `/ALTERNATENAME` fallbacks declared so far.
use anyhow::Result;
use rustc_hash::FxHashSet;
use std::collections::BTreeSet;
use std::sync::Arc;

/// An `/ALTERNATENAME` pair: a name's spelling, the name and its fallback.
pub type Alternate = (Arc<[u8]>, usize, usize);

/// Fewer fallbacks than this are visited every round.
const FEW: usize = 32;

/// What a round found and left queued.
#[derive(Clone, Copy)]
pub struct FallbackRound {
    pub discovered: bool,
    pub pending: bool,
}

impl FallbackRound {
    pub fn settled(self) -> bool {
        !self.discovered && !self.pending
    }
}

/// The fallbacks, those the last round set, and all by both names.
#[derive(Default)]
pub struct Rounds {
    /// In lld-link's order (a map by source name): their targets' members
    /// load and initialize in it.
    pub declared: Vec<Alternate>,
    set: Vec<usize>,
    /// Each name with the place of a fallback that has it, sorted.
    by_name: Vec<(usize, usize)>,
    /// Whether nothing but the last round has changed what the next finds.
    pub quiet: bool,
}

impl Rounds {
    /// Start a round over `declared`, which a quiet round has seen before.
    pub fn begin(&mut self, quiet: bool, declared: &[Alternate]) -> bool {
        self.quiet &= quiet;
        if !self.quiet {
            self.by_name.clear();
            self.declared = declared.to_vec();
            self.declared.sort_by(|a, b| a.0.cmp(&b.0));
        }
        self.quiet
    }

    /// Call `set` with the name and target of each fallback in order, and
    /// return whether it set any. A quiet round calls it only where the last
    /// call came before the name was a set fallback's target or the target
    /// was a name set.
    pub fn next(&mut self, mut set: impl FnMut(usize, usize) -> Result<bool>) -> Result<bool> {
        if !self.quiet || self.declared.len() < FEW { self.visit_all(&mut set) } else { self.visit_changed(&mut set) }
    }

    fn visit_all(&mut self, set: &mut impl FnMut(usize, usize) -> Result<bool>) -> Result<bool> {
        self.set.clear();
        for (at, &(_, from, to)) in self.declared.iter().enumerate() {
            if set(from, to)? {
                self.set.push(at);
            }
        }
        Ok(!self.set.is_empty())
    }

    fn visit_changed(&mut self, set: &mut impl FnMut(usize, usize) -> Result<bool>) -> Result<bool> {
        let last = std::mem::take(&mut self.set);
        if self.by_name.is_empty() {
            self.by_name = by_name(&self.declared);
        }
        // Many fallbacks can share a target, so add a name's list only once:
        // for the last set, those before it, and in this round, for the first
        // set, those after it. The others set would add some of the same.
        let mut waiting = before(&self.declared, &self.by_name, &last);
        let mut added = FxHashSet::default();
        while let Some(at) = waiting.pop_first() {
            let (_, from, to) = self.declared[at];
            if set(from, to)? {
                self.set.push(at);
                for name in [from, to] {
                    if added.insert(name) {
                        add_later(&mut waiting, &self.by_name, name, at);
                    }
                }
            }
        }
        Ok(!self.set.is_empty())
    }
}

fn by_name(declared: &[Alternate]) -> Vec<(usize, usize)> {
    let mut places = Vec::with_capacity(2 * declared.len());
    for (at, &(_, from, to)) in declared.iter().enumerate() {
        places.push((from, at));
        places.push((to, at));
    }
    places.sort_unstable();
    places
}

/// The fallbacks with a name of one of `last`, a round's, that came before it.
fn before(declared: &[Alternate], by_name: &[(usize, usize)], last: &[usize]) -> BTreeSet<usize> {
    let (mut waiting, mut added) = (BTreeSet::new(), FxHashSet::default());
    for &set in last.iter().rev() {
        let (_, from, to) = declared[set];
        for name in [from, to] {
            if added.insert(name) {
                for &(other, at) in &by_name[by_name.partition_point(|&(other, _)| other < name)..] {
                    if other != name || at >= set {
                        break;
                    }
                    waiting.insert(at);
                }
            }
        }
    }
    waiting
}

/// Let the fallbacks with this name that come after `set` wait.
fn add_later(waiting: &mut BTreeSet<usize>, by_name: &[(usize, usize)], name: usize, set: usize) {
    for &(other, at) in &by_name[by_name.partition_point(|&place| place <= (name, set))..] {
        if other != name {
            break;
        }
        waiting.insert(at);
    }
}

#[test]
fn quiet_rounds_set_what_full_rounds_do() {
    let mut state = 1u32;
    let mut random = |below: usize| {
        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        (state >> 16) as usize % below
    };
    for case in 0..400 {
        let names = 40 + random(60);
        let far = if case % 2 == 0 { names } else { 3 };
        let declared: Vec<Alternate> = (0..names)
            .map(|from| (format!("{:04}", random(1000)).into_bytes().into(), from, (from + random(far)) % names))
            .collect();
        let referenced: Vec<bool> = (0..names).map(|_| random(3) != 0).collect();
        let provided: Vec<bool> = (0..names).map(|_| random(20) == 0).collect();
        let run = |quiet: bool| {
            let (mut referenced, mut aliased) = (referenced.clone(), vec![false; names]);
            let (mut rounds, mut log) = (Rounds::default(), Vec::new());
            loop {
                rounds.begin(quiet, &declared);
                let new = rounds.next(|from, to| {
                    let set = referenced[from] && !aliased[from] && (provided[to] || aliased[to]);
                    if set {
                        (aliased[from], referenced[to]) = (true, true);
                        log.push(from);
                    }
                    Ok(set)
                });
                log.push(names);
                if !new.unwrap() {
                    return log;
                }
                rounds.quiet = true;
            }
        };
        assert_eq!(run(true), run(false));
    }
}

#[test]
fn fallbacks_of_one_target_wait_once_each() {
    // Each of these comes up twice: 40,000 waiting for each of 40,000 set
    // would take gigabytes.
    let count = 40_000;
    let declared: Vec<Alternate> =
        (0..count).map(|from| (format!("{from:05}").into_bytes().into(), from, count)).collect();
    let mut rounds = Rounds::default();
    rounds.begin(false, &declared);
    assert!(rounds.next(|_, _| Ok(true)).unwrap());
    rounds.quiet = true;
    assert!(rounds.begin(true, &declared));
    let mut asked = 0;
    let set = |from, _| {
        assert_eq!(from, asked);
        asked += 1;
        Ok(true)
    };
    assert!(rounds.next(set).unwrap());
    assert_eq!(asked, count);
}

#[test]
fn fallback_round_exhausts_both_sources_of_progress() {
    for discovered in [false, true] {
        for pending in [false, true] {
            let round = FallbackRound { discovered, pending };
            assert_eq!(round.settled(), (discovered, pending) == (false, false));
        }
    }
}
