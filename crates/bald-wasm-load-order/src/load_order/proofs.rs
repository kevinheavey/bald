use super::{Name, Variants, extraction_trigger};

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
    let lookup = (first != second).then_some(|id: usize| (id == 0).then_some(&variants));
    let trigger = extraction_trigger(&definitions, pending, &state, lookup);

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
