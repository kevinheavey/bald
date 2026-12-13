//! The order a PE patch takes objects to have loaded in: the selection order
//! it keeps, which a patch that admitted a reordered selection publishes.
use bald_pe_incr_state::state::State;

/// Whether object `a` loaded before object `b` in the link: their order
/// in the selection order the patch keeps (`roots.selection_order`),
/// which a patch that admitted a reordered selection publishes, or by
/// index (the full link's load order) for objects outside it.
pub fn loads_before(state: &State<'_>, a: usize, b: usize) -> bool {
    let ranks = state.load_ranks.get_or_init(|| {
        let mut ranks = vec![u32::MAX; state.objects.len()];
        let order = state.roots.as_ref().and_then(|r| r.selection_order.as_ref()).and_then(|o| o.owners.as_deref());
        for (at, &owner) in order.unwrap_or(&[]).iter().enumerate() {
            if let Some(rank) = ranks.get_mut(owner as usize) {
                *rank = at as u32;
            }
        }
        ranks
    });
    match (ranks.get(a), ranks.get(b)) {
        (Some(&ra), Some(&rb)) if ra != u32::MAX && rb != u32::MAX => ra < rb,
        _ => a < b,
    }
}

/// Whether the objects that loaded before object `oi` are those before it
/// by index, the full link's load order: a reordered selection
/// (`loads_before`) moved nothing across it. Its selection dependencies
/// (`bald_pe_incr_selection_deps`) are then the same in either order, so
/// it can compare them with a row recorded in either. Objects outside the
/// selection order, or with none recorded, compare by index.
pub fn order_stable(state: &State<'_>, oi: usize) -> bool {
    let stable = state.order_stable.get_or_init(|| {
        let order = state.roots.as_ref().and_then(|r| r.selection_order.as_ref()).and_then(|o| o.owners.as_deref());
        let Some(order) = order else { return Vec::new() };
        let mut physical: Vec<u32> = order.to_vec();
        physical.sort_unstable();
        let mut stable = vec![true; state.objects.len()];
        let mut most = None;
        for (at, &owner) in order.iter().enumerate() {
            // The first `at` of the order are the first `at` by index
            // when the largest of them is the `at`-th smallest.
            let prefix = at == 0 || most == Some(physical[at - 1]);
            if let Some(slot) = stable.get_mut(owner as usize) {
                *slot = prefix && physical[at] == owner;
            }
            most = Some(most.map_or(owner, |m: u32| m.max(owner)));
        }
        stable
    });
    stable.get(oi).copied().unwrap_or(true)
}
