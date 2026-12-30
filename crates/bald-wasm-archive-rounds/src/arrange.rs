//! Put the objects in the order in which wasm-ld lists them.
use crate::state::State;
use bald_wasm_resolution::comdat::reselect_comdats;
use bald_wasm_resolution::reorder::{activate, permute, replay_definitions};
use bald_wasm_resolution::winner::Rules;
use hashbrown::HashSet;

/// What the replayed order says of the objects, by their old numbers.
pub struct Arrangement<'x> {
    /// The order in which wasm-ld decides on COMDAT groups.
    pub parse: &'x [usize],
    /// The order in which it lists the objects.
    pub layout: &'x [usize],
    /// Archive members with objects that it does not extract.
    pub unreached: &'x [usize],
}

fn sorted(order: &[usize]) -> bool {
    let mut last = 0;
    for &object in order {
        if object < last {
            return false;
        }
        last = object;
    }
    true
}

/// Leave out the objects of unreached members, decide on COMDAT groups
/// again if that can change one, and move the objects and their
/// definitions. Whether objects have moved.
pub fn arrange(state: &mut State<'_>, order: &Arrangement<'_>, rules: Rules<'_>) -> bool {
    activate(&mut state.active, &state.members, order.unreached);
    let keeps = order.unreached.is_empty();
    // Parse starts can differ even when all objects finish in input order.
    let rebound = if keeps && sorted(order.parse) {
        false
    } else {
        reselect_comdats(&mut state.objects, &state.active, order.parse, &mut HashSet::new())
    };
    let moves = !sorted(order.layout);
    if moves {
        permute(&mut state.objects, &mut state.active, order.layout);
    }
    if !keeps {
        state.known.slots = None;
    } else if moves || rebound {
        rebind(state, order.layout, rebound, rules);
    }
    moves
}

/// The table of definitions has the objects in their old order.
fn rebind(state: &mut State<'_>, layout: &[usize], rebound: bool, rules: Rules<'_>) {
    let again = state.known.learned.duplicate_definitions || rebound;
    let kept = match &mut state.known.slots {
        Some(slots) => {
            replay_definitions(slots, layout, again, &state.symbols, &state.objects, &state.active, rules).is_some()
        }
        None => return,
    };
    if !kept {
        state.known.slots = None;
    }
}
