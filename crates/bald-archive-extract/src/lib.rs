pub mod member_order;

use anyhow::{Context, Result};
use bald_archive_providers::Symbols;

/// Borrow symbol IDs from either an owned summary or a cached shared summary.
/// Extraction consumes the slices before asking the loader for another member.
pub trait SymbolIds {
    /// Aliases published when the reference-order walk loads this member.
    fn additional_defined(&self) -> &[usize] {
        &[]
    }
    fn defined(&self) -> &[usize];
    fn undefined(&self) -> &[usize];
}
impl SymbolIds for Symbols<usize> {
    fn defined(&self) -> &[usize] {
        &self.defined
    }
    fn undefined(&self) -> &[usize] {
        &self.undefined
    }
}
impl<T: SymbolIds> SymbolIds for std::sync::Arc<T> {
    fn additional_defined(&self) -> &[usize] {
        (**self).additional_defined()
    }
    fn defined(&self) -> &[usize] {
        (**self).defined()
    }
    fn undefined(&self) -> &[usize] {
        (**self).undefined()
    }
}

/// Per-symbol-ID state bits: some input defines the ID; a reference to it
/// was visited.
const DEFINED: u8 = 1;
const REFERENCED: u8 = 2;

fn mark<const BIT: u8>(state: &mut Vec<u8>, id: usize) -> Result<bool> {
    if id >= state.len() {
        let end = id.checked_add(1).context("archive symbol ID overflow")?;
        state.try_reserve(end - state.len())?;
        state.resize(end, 0);
    }
    let previous = state[id];
    state[id] |= BIT;
    Ok(previous & BIT == 0)
}

/// Reachability bits retained for fallback-alias resolution after extraction.
#[derive(Clone, Default)]
pub struct IdState {
    bits: Vec<u8>,
    unresolved_claims: Vec<usize>,
}

/// The state of some IDs next to each other, by their place among them.
pub struct Part<'s>(&'s mut [u8]);

impl<'s> Part<'s> {
    /// A piece of [`IdState::first`].
    pub fn new(bits: &'s mut [u8]) -> Self {
        Self(bits)
    }
    pub fn is_defined(&self, at: usize) -> bool {
        self.0[at] & DEFINED != 0
    }
    pub fn define(&mut self, at: usize) {
        self.0[at] |= DEFINED;
    }
    pub fn reference(&mut self, at: usize) {
        self.0[at] |= REFERENCED;
    }
}

impl IdState {
    /// `self.clone()` by every worker.
    pub fn copy(&self, par: &bald_par::Par) -> Self {
        use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
        let bits = par.iter(&self.bits).with_min_len(1 << 16).copied().collect();
        Self { bits, unresolved_claims: self.unresolved_claims.clone() }
    }

    /// Empty state sized for the current symbol interner; later IDs can grow it.
    pub fn new(symbol_count: usize) -> Result<Self> {
        let mut bits = Vec::new();
        bits.try_reserve(symbol_count)?;
        bits.resize(symbol_count, 0);
        Ok(Self { bits, unresolved_claims: Vec::new() })
    }

    /// Supply definitions established by the caller, including remembered
    /// archive claims that its full restart would treat as eager definitions.
    pub fn add_definitions(&mut self, defined: impl IntoIterator<Item = usize>) -> Result<()> {
        for id in defined {
            mark::<DEFINED>(&mut self.bits, id)?;
        }
        Ok(())
    }

    /// Record a reference and report whether it is newly visited.
    pub fn reference(&mut self, id: usize) -> Result<bool> {
        mark::<REFERENCED>(&mut self.bits, id)
    }

    /// Clear live symbols after generated objects are retired. Archive member
    /// selections are owned separately by the extraction policy.
    pub fn clear(&mut self) {
        self.bits.fill(0);
        self.unresolved_claims.clear();
    }

    /// Whether `other` holds the same marks and claims, however many names
    /// either was sized for.
    pub fn same(&self, other: &Self) -> bool {
        let at = |bits: &[u8], id: usize| bits.get(id).copied().unwrap_or(0);
        (0..self.bits.len().max(other.bits.len())).all(|id| at(&self.bits, id) == at(&other.bits, id))
            && self.unresolved_claims == other.unresolved_claims
    }

    /// How many IDs there is room for.
    pub fn len(&self) -> usize {
        self.bits.len()
    }
    pub fn is_empty(&self) -> bool {
        self.bits.is_empty()
    }
    /// Make room for `symbol_count` IDs.
    pub fn grow(&mut self, symbol_count: usize) {
        if symbol_count > self.bits.len() {
            self.bits.resize(symbol_count, 0);
        }
    }
    /// The state of the first `symbol_count` IDs, to be cut into [`Part`]s:
    /// what happens to one ID never depends on another.
    pub fn first(&mut self, symbol_count: usize) -> &mut [u8] {
        &mut self.bits[..symbol_count]
    }

    /// Remember an archive claim not satisfied by its selected payload.
    pub fn claim(&mut self, id: usize) {
        self.unresolved_claims.push(id);
    }
    /// Borrow the current definitions and pending reference frontier.
    pub fn frontier<'a>(&'a self, queue: &'a [usize], event: u64) -> Frontier<'a> {
        Frontier { queue, state: &self.bits, event, pass: 0 }
    }
    /// Whether every visited claim is satisfied; otherwise replay the scan.
    pub fn can_extend(&self) -> bool {
        self.unresolved_claims.iter().all(|&id| self.is_defined(id))
    }

    pub fn is_defined(&self, id: usize) -> bool {
        self.bits.get(id).is_some_and(|state| state & DEFINED != 0)
    }
    pub fn referenced_undefined(&self, id: usize) -> bool {
        self.bits.get(id).is_some_and(|state| state & (DEFINED | REFERENCED) == REFERENCED)
    }
}

/// Names waiting on the extraction stack, and the definitions made so far.
/// Each pending name will pull its definer unless a member selected before it
/// defines the name, so a loader can prepare those members ahead of the
/// serial selection order.
pub struct Frontier<'s> {
    event: u64,
    pass: usize,
    queue: &'s [usize],
    state: &'s [u8],
}
impl Frontier<'_> {
    pub fn event(&self) -> u64 {
        self.event
    }
    /// The scheduled pass over the member's archive at `event`: with the
    /// event, archive, member and name, the order members load in.
    pub fn pass(&self) -> usize {
        self.pass
    }
    pub fn with_pass(self, pass: usize) -> Self {
        Self { pass, ..self }
    }
    pub fn pending(&self) -> impl Iterator<Item = usize> + '_ {
        self.queue.iter().copied().filter(|&name| !self.is_defined(name))
    }
    pub fn is_defined(&self, id: usize) -> bool {
        self.state.get(id).is_some_and(|state| state & DEFINED != 0)
    }
    /// Whether anything defines or references `id` yet.
    pub fn is_known(&self, id: usize) -> bool {
        self.state.get(id).is_some_and(|&state| state != 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_archive_providers::{IdMemberOrder, IdProviders, MemberOrder, SymbolState};
    use std::collections::HashSet;

    #[test]
    fn flat_provider_rows_keep_empty_members_and_duplicate_claims() {
        let mut order = MemberOrder::<usize>::new([vec![7, 7, 8], vec![], vec![7], vec![9, 8]]);
        assert_eq!(
            match &order.order.providers {
                IdProviders::Multiple(rows) => rows.iter().collect::<Vec<_>>(),
                IdProviders::Single(_) => panic!("multiple provider claims expected"),
            },
            [&[0, 0, 2][..], &[0, 3][..], &[3][..],]
        );
        assert_eq!(order.select([&8]), Some(0));
        assert_eq!(order.first_unselected_provider(&7), Some(2));
        assert_eq!(order.first_unselected_provider(&8), Some(3));
        assert_eq!(order.select([&7, &8]), Some(2));
        assert_eq!(order.select([&8]), Some(3));
        assert_eq!(order.first_unselected_provider(&9), None);
        assert!(!order.is_selected(1));
        let empty = MemberOrder::<usize>::new([vec![], vec![]]);
        assert_eq!(empty.first_unselected_provider(&0), None);
    }

    #[test]
    fn member_order_matches_full_scans_with_discarded_claims_and_cycles() {
        for seed in 0..64u64 {
            let mut random = seed + 1;
            let mut next = || {
                random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
                ((random >> 32) as usize) % 48
            };
            let claims: Vec<_> = (0..32).map(|i| vec![i, next()]).collect();
            let members: Vec<_> = claims
                .iter()
                .enumerate()
                .map(|(i, names)| Symbols {
                    defined: if i % 5 == 0 { vec![] } else { names.clone() },
                    undefined: vec![next(), next(), next()],
                })
                .collect();
            let roots: Vec<_> = (0..12).map(|_| next()).collect();
            for reverse in [false, true] {
                let mut roots = roots.clone();
                if reverse {
                    roots.reverse();
                }
                let mut state = SymbolState::<usize>::default();
                state.define(0);
                for root in &roots {
                    state.reference(*root);
                }
                let mut extraction = MemberOrder::<usize>::new(claims.clone());
                let mut dense = IdMemberOrder::new(48, claims.clone()).unwrap();
                let mut defined = HashSet::from([0]);
                let mut references = roots.into_iter().collect::<HashSet<_>>();
                let mut selected = [false; 32];
                loop {
                    let expected = claims.iter().enumerate().position(|(i, names)| {
                        !selected[i] && names.iter().any(|n| references.contains(n) && !defined.contains(n))
                    });
                    let actual = extraction.select(state.references().iter().filter(|n| !state.is_defined(n)));
                    assert_eq!(
                        dense.select(state.references().iter().filter(|n| !state.is_defined(n))),
                        expected,
                        "dense, seed {seed}, reverse {reverse}"
                    );
                    assert_eq!(actual, expected, "seed {seed}, reverse {reverse}");
                    let Some(index) = actual else { break };
                    selected[index] = true;
                    defined.extend(&members[index].defined);
                    references.extend(&members[index].undefined);
                    for &name in &members[index].defined {
                        state.define(name);
                    }
                    for &name in &members[index].undefined {
                        state.reference(name);
                    }
                }
            }
        }
    }

    #[test]
    fn single_provider_domains_keep_empty_slots_and_replaced_roots() {
        let mut order = IdMemberOrder::new(8, [vec![1, 5], vec![3], vec![], vec![7]]).unwrap();
        assert!(matches!(order.providers, IdProviders::Single(_)));
        assert_eq!(order.select([&7, &3]), Some(1));
        assert_eq!(order.select([&7, &1]), Some(0));
        assert_eq!(order.first_unselected_provider(&5), None);
        for id in [0, 2, 4, 6, 8, usize::MAX] {
            assert_eq!(order.first_unselected_provider(&id), None);
        }
        assert_eq!(order.select([&7]), Some(3));
        assert_eq!(order.select([&1, &3, &5, &7]), None);
        assert!(!order.is_selected(2));
        let duplicate = IdMemberOrder::new(1, [vec![0, 0]]).unwrap();
        assert!(matches!(duplicate.providers, IdProviders::Multiple(_)));
    }

    #[test]
    fn dense_provider_domains_and_replaced_roots() {
        let mut order = IdMemberOrder::new(4, [vec![0], vec![1, 1], vec![1], vec![2], vec![]]).unwrap();
        assert_eq!(order.first_unselected_provider(&2), Some(3));
        assert!(!order.is_selected(3));
        assert_eq!(order.select([&2]), Some(3));
        assert_eq!(order.select([&1]), Some(1));
        // A discarded definition may leave the same root unresolved.
        assert_eq!(order.first_unselected_provider(&1), Some(2));
        assert_eq!(order.select([&1]), Some(2));
        // Replacing roots can reconsider an earlier member, not past selections.
        assert_eq!(order.select([&0, &2]), Some(0));
        assert_eq!(order.select([&0, &1, &2, &3, &usize::MAX]), None);
        assert!(!order.is_selected(4));
        assert!(IdMemberOrder::new(0, [vec![0]]).is_err());
        assert!(IdMemberOrder::new(4, [vec![4]]).is_err());
        assert!(IdMemberOrder::new(usize::MAX, [vec![]]).is_err());
        let mut empty = IdMemberOrder::new(0, [vec![], vec![]]).unwrap();
        assert_eq!(empty.select([&0]), None);
    }

    #[test]
    fn member_order_survives_symbol_restarts_and_reconsiders_earlier_members() {
        let mut extraction = MemberOrder::<&str>::new([vec!["late"], vec!["claim"], vec!["claim"], vec!["start"]]);
        let mut state = SymbolState::<&str>::default();
        state.define("late");
        state.reference("start");
        assert_eq!(extraction.select(["start"].iter()), Some(3));
        // A discarded claim must not prevent trying the next provider.
        assert_eq!(extraction.select(["claim"].iter()), Some(1));
        assert_eq!(extraction.select(["claim"].iter()), Some(2));
        state.define("claim");
        state.reference("claim");
        assert!(state.references().contains("claim"));
        // Retiring generated definitions can expose a previously satisfied
        // root. Keep member selections while rebuilding live symbol presence.
        state.clear();
        assert!(!state.is_defined(&"late"));
        assert!(state.references().is_empty());
        assert_eq!(extraction.select(["start", "late", "claim"].iter()), Some(0));
        assert_eq!(extraction.select(["start", "late", "claim"].iter()), None);
        assert!((0..4).all(|i| extraction.is_selected(i)));
    }

    #[test]
    fn an_unsatisfied_claim_forbids_continuing_until_its_name_is_defined() {
        let mut state = IdState::new(2).unwrap();
        assert!(state.can_extend());
        state.claim(0);
        state.add_definitions([1]).unwrap();
        assert!(!state.can_extend());
        state.add_definitions([0]).unwrap();
        assert!(state.can_extend());
    }
}
