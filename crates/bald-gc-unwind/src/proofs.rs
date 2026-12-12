use super::{ArmedFdeGroup, Fde, InputSectionId, expand_live_dependents};
use std::cell::Cell;

// Two conditional edges and one ordinary edge on four vertices. Include
// arbitrary cycles, aliases, duplicate targets, and any initial root set.
#[kani::proof]
#[kani::unwind(3)]
fn newly_armed_sources_reach_the_least_closed_set() {
    let id = |s: u8| InputSectionId::from_u32(0, u32::from(s));
    let bit = |s: InputSectionId| 1u8 << s.section().get();
    let vertex = || kani::any::<u8>() & 3;
    // Only equality of IDs matters. Relabel the first edge to 1->1
    // or 1->2, retaining every graph shape including a self-loop.
    let (a, b) = (1, if kani::any() { 1 } else { 2 });
    let (c, d, x, y) = (vertex(), vertex(), vertex(), vertex());
    let group = ArmedFdeGroup {
        fdes: vec![Fde { func: id(a), lsda_start: 0, lsda_len: 1 }, Fde { func: id(c), lsda_start: 1, lsda_len: 1 }],
        lsdas: vec![id(b), id(d)],
    };
    let roots = kani::any::<u8>() & 15;
    // Every simple path has length <= 3. Relax all edges simultaneously,
    // independently of the live iterator's visit order and flags.
    let relax = |old: u8| {
        let reached = |from: u8, to: u8| if old & (1 << from) == 0 { 0 } else { 1 << to };
        old | reached(a, b) | reached(c, d) | reached(x, y)
    };
    let closure = relax(relax(relax(roots)));
    // Drain ordinary roots first. The single ordinary edge needs one step.
    let live = Cell::new(if roots & (1 << x) != 0 { roots | (1 << y) } else { roots });
    let pass = || {
        let before = live.get();
        let mut expanded = 0u8;
        // A one-bit queue suffices for the one ordinary edge. Like the
        // caller, drain it only after the current LSDA pass returns.
        let mut pending = false;
        let (found, changed) = expand_live_dependents(
            &group,
            |s| live.get() & bit(s) != 0,
            |source, target| {
                assert!(live.get() & bit(source) != 0);
                let old = live.replace(live.get() | bit(target));
                old & bit(target) == 0
            },
            |target, _| {
                assert!(expanded & bit(target) == 0);
                expanded |= bit(target);
                pending |= target == id(x);
            },
        );
        let added = live.get() ^ before;
        assert!(changed == (added != 0));
        assert!(expanded == added);
        assert!(found.is_empty());
        assert!(pending == (added & (1 << x) != 0));
        if pending {
            live.set(live.get() | (1 << y));
        }
        (changed, pending)
    };
    // Each changed pass consumes at least one of the two FDE edges.
    // Stop on the first unchanged pass. A third must be quiescent.
    if pass().0 {
        let (changed, pending) = pass();
        kani::cover!(changed && !pending, "second round without ordinary edges");
        if changed {
            assert!(!pass().0);
        }
    }
    assert!(live.get() == closure);
    kani::cover!(b == d && a != c && closure != roots, "duplicate dependent");
    kani::cover!(roots.count_ones() == 1 && closure == 15, "three-edge chain");
}
