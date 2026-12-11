use super::{ResolvedWraps, WrapResolution};
use std::mem::ManuallyDrop;

// Start at the archive handoff with two distinct, ordered requests. Both
// availability results are independent because extraction can add symbols.
#[kani::proof]
#[kani::unwind(4)]
fn a_second_unrelated_request_uses_only_the_current_symbol_table() {
    let name = "d";
    let first_present: bool = kani::any();
    let next_present: bool = kani::any();
    let requests = ManuallyDrop::new(["x".to_owned(), name.to_owned()]);
    let mut decisions = WrapResolution { pending: requests.iter(), selected: ResolvedWraps(Vec::new()) };
    assert!(decisions.next(|query| {
        assert_eq!(query.as_ptr(), requests[0].as_ptr());
        first_present
    }));
    assert_eq!(decisions.names().len(), usize::from(first_present));
    assert!(decisions.next(|query| {
        assert_eq!(query.as_ptr(), requests[1].as_ptr());
        next_present
    }));
    assert!(!decisions.next(|_| panic!("a completed request was reconsidered")));
    let resolved = ManuallyDrop::new(decisions.finish());
    let selected = resolved.names();
    let next_selected = next_present;
    assert_eq!(selected.len(), usize::from(first_present) + usize::from(next_selected));
    if first_present {
        assert_eq!(selected[0].as_bytes(), &[b'x']);
    }
    if next_selected {
        let value = &selected[usize::from(first_present)];
        assert_eq!(value.len(), name.len());
        let index: usize = kani::any();
        if index < name.len() {
            assert_eq!(value.as_bytes()[index], name.as_bytes()[index]);
        }
    }
    kani::cover!(first_present && !next_present);
    kani::cover!(!first_present && next_present);
}

// At the next archive decision the prior original is either x or a different
// name. Both states have the same allocation layout.
fn check_alias_step(alias: &str) {
    let original_selected: bool = kani::any();
    let present: bool = kani::any();
    let prior = if original_selected { "x" } else { "z" };
    let mut selected = Vec::with_capacity(2);
    selected.push(prior.to_owned());
    let requests = ManuallyDrop::new([alias.to_owned()]);
    let mut decisions = WrapResolution { pending: requests.iter(), selected: ResolvedWraps(selected) };
    assert!(decisions.next(|query| {
        assert_eq!(query.as_ptr(), requests[0].as_ptr());
        present
    }));
    assert!(!decisions.next(|_| panic!("a completed alias was reconsidered")));
    let resolved = ManuallyDrop::new(decisions.finish());
    let names = resolved.names();
    assert_eq!(names.len(), 1 + usize::from(present || original_selected));
    assert_eq!(names[0].as_bytes()[0], prior.as_bytes()[0]);
    if present || original_selected {
        assert_eq!(names[1].len(), alias.len());
        let index: usize = kani::any();
        if index < alias.len() {
            assert_eq!(names[1].as_bytes()[index], alias.as_bytes()[index]);
        }
    }
    kani::cover!(original_selected && !present);
    kani::cover!(!original_selected && !present);
}

#[kani::proof]
// memcmp walks the eight-byte alias names.
#[kani::unwind(9)]
fn a_real_alias_requires_a_present_symbol_or_a_previously_selected_original() {
    check_alias_step("__real_x");
}

#[kani::proof]
// memcmp walks the eight-byte alias names.
#[kani::unwind(9)]
fn a_wrapper_alias_requires_a_present_symbol_or_a_previously_selected_original() {
    check_alias_step("__wrap_x");
}

#[kani::proof]
#[kani::unwind(13)]
fn wrap_alias_lookup_removes_exactly_one_complete_prefix() {
    let bytes = kani::any::<[u8; 12]>().map(|b| b & 0x7f);
    let len: usize = kani::any();
    kani::assume(len <= bytes.len());
    let symbol = &std::str::from_utf8(&bytes).unwrap()[..len];
    let expected = matches!(
        symbol.as_bytes(),
        [b'_', b'_', b'r', b'e', b'a', b'l', b'_', ..] | [b'_', b'_', b'w', b'r', b'a', b'p', b'_', ..]
    );
    let target = super::alias_target(symbol);
    assert_eq!(target.is_some(), expected);
    if let Some(target) = target {
        assert_eq!(target.len() + 7, len);
        let index: usize = kani::any();
        if index < target.len() {
            assert_eq!(target.as_bytes()[index], bytes[index + 7]);
        }
    }
    kani::cover!(symbol == "__real_");
    kani::cover!(symbol == "__wrap_x");
    kani::cover!(symbol == "__reaL_x");
}
