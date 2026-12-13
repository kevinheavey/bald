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
