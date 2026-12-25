//! Rounds over the `/ALTERNATENAME` fallbacks declared so far.
use anyhow::Result;
use rustc_hash::FxHashMap;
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
    by_name: FxHashMap<usize, Vec<usize>>,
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
        let Self { declared, by_name, .. } = self;
        let last = std::mem::take(&mut self.set);
        if !self.quiet || declared.len() < FEW {
            for (at, &(_, from, to)) in declared.iter().enumerate() {
                if set(from, to)? {
                    self.set.push(at);
                }
            }
            return Ok(!self.set.is_empty());
        }
        if by_name.is_empty() {
            for (at, &(_, from, to)) in declared.iter().enumerate() {
                by_name.entry(from).or_default().push(at);
                by_name.entry(to).or_default().push(at);
            }
        }
        let related =
            |at: usize| [declared[at].1, declared[at].2].into_iter().flat_map(|name| &by_name[&name]).copied();
        let mut waiting: BTreeSet<usize> =
            last.iter().flat_map(|&set| related(set).filter(move |&at| at < set)).collect();
        while let Some(at) = waiting.pop_first() {
            if set(declared[at].1, declared[at].2)? {
                self.set.push(at);
                waiting.extend(related(at).filter(|&later| later > at));
            }
        }
        Ok(!self.set.is_empty())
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
fn fallback_round_exhausts_both_sources_of_progress() {
    for discovered in [false, true] {
        for pending in [false, true] {
            let round = FallbackRound { discovered, pending };
            assert_eq!(round.settled(), (discovered, pending) == (false, false));
        }
    }
}
