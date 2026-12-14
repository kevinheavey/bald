use super::{Member, Name, Variants};

#[kani::proof]
#[kani::unwind(4)]
fn unfilled_signature_extracts_the_later_provider() {
    let called: bool = kani::any();
    let weak_reference: bool = kani::any();
    let weak_definition: bool = kani::any();
    let (reference, first, second): (u32, u32, u32) = kani::any();

    let mut variants = Variants::default();
    variants.add(reference, called, false, weak_reference);
    variants.add(first, false, true, true);
    variants.add(second, false, true, weak_definition);

    // Name 0 had two definitions. Name 1 can independently need this
    // member. The first matching definition determines the trigger.
    let other: bool = kani::any();
    let pending = other || kani::any::<bool>();
    let state = [Name::Defined(1), if other { Name::Undefined } else { Name::Absent }];
    let variant_first: bool = kani::any();
    let definitions = if variant_first { [0, 1] } else { [1, 0] };
    let mut member = if pending { Member::Pending } else { Member::Waiting };
    let pending = member.begin_offer();
    let mut trigger = None;
    for (index, &id) in definitions.iter().enumerate() {
        let lookup = (first != second).then_some(|| id == 0 && variants.undefined());
        if member.triggers(pending, state[id], lookup) {
            assert!(member.extract());
            trigger = Some(index);
        }
    }

    // Only a direct call preserves its signature across a mismatched
    // definition. A weak definition of that original signature then
    // makes the call primary again without satisfying it.
    let missed = first != reference && second == reference;
    let needed = called && !weak_reference && missed && weak_definition;
    let expected = match (needed, other) {
        (true, true) => Some(0),
        (true, false) => Some(usize::from(!variant_first)),
        (false, true) => Some(usize::from(variant_first)),
        (false, false) => None,
    };
    assert!(trigger == expected);
    kani::cover!(!pending && needed && trigger == Some(1));
    kani::cover!(needed && other && definitions[0] == 0);
    kani::cover!(needed && other && definitions[0] == 1);
    kani::cover!(missed && called && weak_reference && weak_definition && trigger.is_none());
    kani::cover!(missed && called && !weak_reference && !weak_definition && trigger.is_none());
    kani::cover!(missed && !called && !weak_reference && weak_definition && trigger.is_none());
}

// Project an arbitrary chronological prefix onto one provider. Before
// its unique offer only earlier references matter. Afterwards the only
// question is whether it has already been extracted.
#[kani::proof]
fn provider_remembers_early_demand_and_never_extracts_twice() {
    let mut initial = Member::Waiting;
    assert!(!initial.begin_offer() && initial == Member::Lazy);
    let referenced: bool = kani::any();
    let mut before = if referenced { Member::Pending } else { Member::Waiting };
    let again: bool = kani::any();
    if again {
        assert!(!before.reference());
        assert!(before == Member::Pending);
    }
    assert!(before.begin_offer() == (referenced || again));
    assert!(before == Member::Lazy);

    // A late reference or a forced root can immediately extract an
    // offered provider. A repeated extraction must have no effect.
    let taken: bool = kani::any();
    let mut after = if taken { Member::Extracted } else { Member::Lazy };
    let root: bool = kani::any();
    let emitted = (root || after.reference()) && after.extract();
    assert!(emitted == !taken);
    assert!(after == Member::Extracted);
    kani::cover!(referenced && again);
    kani::cover!(!referenced && again);
    kani::cover!(taken && root && !emitted);
    kani::cover!(!taken && !root && emitted);
}

// Induct over any number of names offered by one member. Once an
// extraction is emitted, even changes to demand during recursive
// parsing must not allow another name to extract that member.
#[kani::proof]
fn only_the_first_demand_in_an_offer_extracts() {
    let pending: bool = kani::any();
    let mut initial = if pending { Member::Pending } else { Member::Waiting };
    assert!(initial.begin_offer() == pending);
    assert!(initial == Member::Lazy);

    let earlier: bool = kani::any();
    let mut member = if earlier { Member::Extracted } else { Member::Lazy };
    let name = match kani::any::<u8>() {
        0 => Name::Absent,
        1 => Name::Provided,
        2 => Name::Undefined,
        _ => Name::Defined(kani::any()),
    };
    let tracked: bool = kani::any();
    let unresolved: bool = kani::any();
    let ordinary = name == Name::Undefined && pending;
    let variant = matches!(name, Name::Defined(_)) && tracked && unresolved;
    let needed = ordinary || variant;
    let trigger = member.triggers(pending, name, tracked.then_some(|| unresolved));
    assert!(trigger == (!earlier && needed));
    if trigger {
        assert!(member.extract());
    }
    assert!((member == Member::Lazy) == !(earlier || needed));
    assert!((member == Member::Extracted) == (earlier || needed));
    kani::cover!(variant && !pending && trigger);
    kani::cover!(ordinary && !tracked && trigger);
    kani::cover!(earlier && variant && !trigger);
    kani::cover!(earlier && ordinary && !trigger);
    kani::cover!(tracked && unresolved && name == Name::Provided && member == Member::Lazy);
}

// Preallocate the move list and check on every push that the two
// winner slots suffice. Only allocator growth is outside the proof.
#[allow(dead_code, reason = "used by kani::stub")]
fn reserved<T>() -> Vec<T> {
    Vec::with_capacity(2)
}

#[allow(dead_code, reason = "used by kani::stub")]
fn reserved_push<T, A: std::alloc::Allocator>(list: &mut Vec<T, A>, entry: T) {
    assert!(list.push_within_capacity(entry).is_ok());
}

// Three files are the smallest domain where a permutation can differ
// from its inverse. Each losing file can have a discarded copy or a
// strong reference at the winning symbol's original index.
#[kani::proof]
#[kani::stub(std::vec::Vec::new, reserved)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(4)]
fn permuted_definitions_follow_their_original_owners_once() {
    use super::{Symbol, Symbols};
    let permutation: u8 = kani::any();
    let order: &[usize] = match permutation {
        0 => &[0, 1],
        1 => &[1, 0],
        2 => &[0, 1, 2],
        3 => &[1, 0, 2],
        4 => &[0, 2, 1],
        5 => &[2, 1, 0],
        6 => &[1, 2, 0],
        _ => &[2, 0, 1],
    };
    let x = kani::any_where(|i: &usize| *i < order.len());
    let y = kani::any_where(|i: &usize| *i < order.len());
    let first = kani::any::<u32>() as usize;
    let second = kani::any::<u32>() as usize;
    kani::assume(first < second);

    let copies: [bool; 3] = kani::any();
    let other: [bool; 3] = kani::any();
    let x_entry = |file: usize| Symbol::new(0, first, file == x || copies[file]);
    let y_entry = |file: usize| Symbol::new(2, second, file == y || other[file]);
    let mut symbols = Symbols {
        symbols: vec![x_entry(0), y_entry(0), x_entry(1), y_entry(1), x_entry(2), y_entry(2)],
        ranges: vec![(0, 2), (2, 4), (4, 6)],
    };
    symbols.ranges.truncate(order.len());
    symbols.symbols.truncate(order.len() * 2);
    let mut slots = [Some(("x", (x, first))), None, Some(("y", (y, second)))];
    symbols.move_definitions(&mut slots, order);
    let (name, (new_x, i)) = slots[0].unwrap();
    let (other_name, (new_y, j)) = slots[2].unwrap();
    assert!(order[new_x] == x && order[new_y] == y);
    assert!(i == first && j == second && name == "x" && other_name == "y");
    assert!(slots[1].is_none());

    let swap = permutation == 1;
    kani::cover!(swap && x == 1 && copies[0], "winner swaps with discarded copy");
    kani::cover!(swap && y == 1 && !other[0], "winner swaps with strong reference");
    kani::cover!(new_x == x && new_y == y && x != y, "owners do not move");
    kani::cover!(permutation == 6 && x == 2 && new_x == 1 && copies[1], "cycle passes a discarded copy");
    kani::cover!(new_x == y && new_y == x && x != y, "different winners exchange places");
    kani::cover!(new_x == new_y && new_x != x, "two winners in one moved file");
}

// The variant table is empty. Only its unused hasher needs a TLS seed.
struct Seed<T>(std::marker::PhantomData<T>);
#[allow(dead_code, reason = "called by Kani stubbing")]
impl<T: 'static> Seed<T> {
    fn with<F: FnOnce(&T) -> R, R>(_: &'static std::thread::LocalKey<T>, f: F) -> R {
        let value = std::cell::Cell::new((0u64, 0u64));
        f((&value as &dyn std::any::Any).downcast_ref::<T>().unwrap())
    }
}

// Model the parser cursor at each strong reference. The production
// extraction code alone records the suspension and opens the child.
#[kani::proof]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, Seed::<std::cell::Cell<(u64, u64)>>::with)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(4)]
fn extraction_suspends_the_innermost_file_at_its_actual_symbol() {
    use super::{Input, ListOrder, Order, Parse, ParseOrder, Replay, Symbol, Symbols};
    let (outer, trigger): (u32, u32) = kani::any();
    kani::assume(trigger != 0);
    let earlier: bool = kani::any();
    // Archive member indices and symbol IDs are separate namespaces.
    let first = usize::from(kani::any::<bool>());
    let second = 1 - first;
    let symbols = Symbols {
        symbols: vec![
            Symbol::new(first, outer as usize, false),
            Symbol::new(first, 0, true),
            Symbol::new(second, trigger as usize, false),
            Symbol::new(second, 0, true),
        ],
        ranges: vec![(0, 0), (0, 1), (1, 3), (3, 4)],
    };
    let input = Input {
        trace: false,
        eager: 2,
        positions: &[0, 0],
        definitions: &[&[first], &[second]],
        provider: &|id| Some(usize::from(id != first)),
        members: &[Some(2), Some(3)],
        symbols: &symbols,
        bitcode: &Symbols::default(),
        bitcode_positions: &[],
        bitcode_members: &[None, None],
        selected_for: &[Some(first), Some(second)],
        roots: &[],
        generated: &[],
        active: &[earlier, true, true, true],
        names: 2,
        libraries: &[],
        variants: &[],
    };
    let mut replay = Replay::<false> {
        input: &input,
        state: vec![Name::Absent; 2],
        members: vec![Member::Lazy; 2],
        stack: Vec::with_capacity(3),
        progress: vec![Parse::Unplaced; 4],
        contested: vec![false; 2],
        next_symbol_rank: 0,
        variants: std::collections::HashMap::new(),
        order: Order {
            symbol_ranks: vec![usize::MAX; 2],
            object_end_ranks: vec![usize::MAX; 4],
            trace: vec![],
            extractions: Vec::with_capacity(2),
            parse: ParseOrder(Vec::with_capacity(4)),
            list: ListOrder(Vec::with_capacity(4)),
            first_definitions: vec![],
            suspensions: Vec::with_capacity(2),
            contested: vec![],
            shared_weak: vec![],
            bitcode_parse: vec![],
            file_parse: vec![],
            unselected: vec![],
            unreached: vec![],
        },
    };
    if earlier {
        replay.progress[0] = Parse::Listed;
        replay.order.parse.0.push(0);
        replay.order.list.0.push(0);
    }
    replay.begin::<false>(1);
    replay.stack[0].1 = 1;
    replay.reference(first);
    assert!(replay.stack[1] == (2, 0));
    replay.stack[1].1 = 2;
    replay.reference(second);
    assert!(replay.stack[2] == (3, 0));
    replay.reference(second); // Repeated demand cannot suspend another file.

    let order = &replay.order;
    let done = usize::from(earlier);
    assert!(order.suspensions.len() == 2);
    assert!(order.suspensions[0] == (1, outer as usize, done));
    assert!(order.suspensions[1] == (2, trigger as usize, done));
    let parsed = &order.parse.comdats()[done..];
    assert!(parsed.len() == 3 && parsed[0] == 1 && parsed[1] == 2 && parsed[2] == 3);
    assert!(order.list.layout().len() == done);
    assert!(order.extractions.len() == 2);
    assert!(order.extractions[0] == (0, Some(first)) && order.extractions[1] == (1, Some(second)));
    kani::cover!(earlier && trigger > outer, "finished prefix before nested extraction");
    kani::cover!(!earlier && outer > trigger, "nested extraction before any file finishes");
    kani::cover!(outer == trigger && outer != 0, "same symbol position in two files");
}
