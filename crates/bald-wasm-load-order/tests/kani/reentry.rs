// Members 0 and 1 offered names 0 and 2 before the signature conflict. The
// later offer (member 2) can now extract for either name 0 or name 1.
// Project the nested parses onto their references, as in X149. The
// native replay also processes all definitions and returns to the caller.
fn competing_offer(
    state: [Name; 2],
    definitions: &[usize],
    pending: bool,
    variants: Option<&Variants>,
) -> Option<usize> {
    use super::{Input, Parse, Symbol, Symbols};
    let position: u32 = kani::any();
    let first = usize::from(kani::any::<bool>());
    let symbols = Symbols {
        symbols: vec![
            Symbol::new(first, 0, false),
            Symbol::new(1 - first, 1, false),
            Symbol::new(2, position as usize, false),
        ],
        ranges: vec![(0, 0), (0, 0), (0, 0), (0, 2), (2, 3)],
    };
    let input = Input {
        trace: false,
        eager: 3,
        positions: &[2, 2, 3],
        definitions: &[&[0], &[2], definitions],
        provider: &|id| Some([0, 2, 1][id]),
        members: &[None, Some(3), Some(4)],
        symbols: &symbols,
        bitcode: &Symbols::default(),
        bitcode_positions: &[],
        met: &[],
        met_names: &std::collections::HashSet::new(),
        bitcode_members: &[None; 3],
        selected_for: &[None, Some(2), None],
        roots: &[],
        generated: &[],
        active: &[true; 5],
        names: 3,
        libraries: &[],
        variants: &[],
    };
    let mut replay = nested_replay(&input);
    replay.state[0] = state[0];
    replay.state[1] = state[1];
    for file in 0..3 {
        replay.progress[file] = Parse::Listed;
        replay.order.parse.0.push(file);
        replay.order.list.0.push(file);
    }
    replay.members[2] = if pending { Member::Pending } else { Member::Waiting };
    let pending = replay.members[2].begin_offer();
    let lookup = |id| variants.map(move |v| move || id == 0 && v.undefined());
    let trigger = definitions.iter().position(|&id| replay.members[2].triggers(pending, replay.state[id], lookup(id)));
    let index = trigger?;
    let id = definitions[index];
    replay.extract(2, id);
    replay.stack[0].1 = 1;
    replay.reference(2);
    // The child asks for the caller's still-unfilled name and the
    // already-defined shared name, in either order.
    if first == 0 {
        replay.stack[1].1 = 1;
        replay.reference(0);
        replay.stack[1].1 = 2;
        replay.reference(1);
    } else {
        replay.stack[1].1 = 1;
        replay.reference(1);
        replay.stack[1].1 = 2;
        replay.reference(0);
    }
    if index == 0 {
        let next = definitions[1];
        assert!(!replay.members[2].triggers(pending, replay.state[next], lookup(next)));
    }
    assert!(replay.state[0] == Name::Defined(1) && replay.state[1] == Name::Undefined);
    assert!(
        replay.members[0] == Member::Lazy
            && replay.members[1] == Member::Extracted
            && replay.members[2] == Member::Extracted
    );
    assert!(replay.stack.len() == 2 && replay.stack[0] == (4, 1) && replay.stack[1] == (3, 2));
    let order = &replay.order;
    assert!(order.extractions.len() == 2);
    assert!(order.extractions[0] == (2, Some(id)) && order.extractions[1] == (1, Some(2)));
    assert!(order.suspensions.len() == 1 && order.suspensions[0] == (4, position as usize, 3));
    kani::cover!(id == 0 && first == 1, "variant extracts caller before the child asks for its other name");
    kani::cover!(id == 1 && first == 0, "ordinary demand extracts caller before child revisits a definition");
    trigger
}

fn nested_replay<'a>(input: &'a super::Input<'a>) -> super::Replay<'a, false> {
    use super::{ListOrder, Order, Parse, ParseOrder, Replay};
    Replay::<false> {
        input,
        state: vec![Name::Absent; input.names],
        members: vec![Member::Lazy; input.members.len()],
        stack: Vec::with_capacity(3),
        progress: vec![Parse::Unplaced; input.active.len()],
        contested: vec![false; input.names],
        next_symbol_rank: 0,
        variants: std::collections::HashMap::new(),
        order: Order {
            symbol_ranks: vec![usize::MAX; input.names],
            object_end_ranks: vec![usize::MAX; input.active.len()],
            trace: vec![],
            extractions: Vec::with_capacity(input.members.len()),
            parse: ParseOrder(Vec::with_capacity(input.active.len())),
            list: ListOrder(Vec::with_capacity(input.active.len())),
            first_definitions: vec![],
            suspensions: Vec::with_capacity(2),
            contested: vec![],
            shared_weak: vec![],
            bitcode_parse: vec![],
            file_parse: vec![],
            unselected: vec![],
            unreached: vec![],
        },
    }
}
