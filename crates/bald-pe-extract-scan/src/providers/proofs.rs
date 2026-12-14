use super::Member;
use std::cell::RefCell;

// The name directory has only a bare name and its slot. Candidate lists
// after the first definer are empty, including repeated archives.
struct Imports(Option<usize>);
impl Imports {
    fn is_empty(&self) -> bool {
        self.0.is_none()
    }
    fn get(&self, id: &usize) -> Option<&usize> {
        self.0.as_ref().filter(|_| *id == 0)
    }
    fn contains_key(&self, id: &usize) -> bool {
        self.get(id).is_some()
    }
}

struct Candidates;
impl Candidates {
    fn providers(&self, _: usize, _: Option<Member>) -> impl Iterator<Item = Member> {
        std::iter::empty()
    }
}

pub struct Providers {
    auto_imports: Imports,
    references: RefCell<Vec<u64>>,
    ranks: Vec<usize>,
    group_ends: Option<Vec<usize>>,
    candidates: Candidates,
}

include!("choice.rs");

// Two positions are either independent or one rescan group. Each ID has
// at most one member, and the same member may provide both.
#[kani::proof]
#[kani::unwind(3)]
fn bare_reference_cannot_reload_an_already_defined_import() {
    let (has_direct, direct_second, slot_second, defined): (bool, bool, bool, bool) = kani::any();
    let direct = (usize::from(direct_second), kani::any::<u64>());
    let slot = (usize::from(slot_second), kani::any::<u64>());
    let definers = [has_direct.then_some(direct), Some(slot)];
    let grouped: bool = kani::any();
    let providers = Providers {
        candidates: Candidates,
        auto_imports: Imports(Some(1)),
        references: Default::default(),
        ranks: vec![0, usize::from(!grouped)],
        group_ends: grouped.then(|| vec![1, 0]),
    };
    // Record references out of order. In a two-slot group the next
    // provider is the slot matching the earliest event's parity.
    let (a, b): (u16, u16) = kani::any();
    let first = if grouped { a.min(b) } else { 0 };
    providers.reference_at(0, if grouped { u64::from(a) } else { 0 });
    providers.reference_at(0, if grouped { u64::from(b) } else { 0 });
    let second_first = first % 2 != 0;
    if grouped {
        let event = u64::from(first);
        assert!(providers.arrival(0, 0) == event + u64::from(second_first));
        assert!(providers.arrival(0, 1) == event + u64::from(!second_first));
    }
    let member = providers.resolve(0, &definers).unwrap();
    let retry = providers.direct_after_import(0, member, &definers);
    let direct_wins = has_direct && (direct_second == slot_second || direct_second == second_first);
    assert!(retry == (has_direct && !direct_wins).then_some(direct));
    assert!(member == if direct_wins { direct } else { slot });
    // Definition bits from the extraction frontier: bare and __imp_.
    let frontier = [false, defined];
    let skip = providers.import_satisfied(0, member, &definers, |id| frontier[id]);
    assert!(skip == (defined && !direct_wins));
    kani::cover!(skip && !has_direct, "defined slot with no bare provider");
    kani::cover!(skip && has_direct && second_first, "rescan slot beats later direct member");
    kani::cover!(!skip && !defined && !has_direct, "slot still needed");
    kani::cover!(!skip && defined && has_direct && direct == slot, "member also defines bare symbol");
    kani::cover!(!skip && defined && !direct_second && slot_second, "direct provider wins");
}
