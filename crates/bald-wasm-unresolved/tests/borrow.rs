use bald_wasm_unresolved::{Action, Flag, Policy, Requests};

#[test]
fn invalid_policy_borrows_the_winning_operand_even_when_allowed() {
    // Equal contents in distinct allocations expose which operand the
    // diagnostic borrows. The Lean model compares string contents.
    let first = String::from("ignore-allλ");
    let last = first.clone();
    assert!(!std::ptr::eq(first.as_str(), last.as_str()));
    let mut q = Requests::default();
    q.apply(Flag::Warn);
    q.apply(Flag::Symbols(&first));
    q.apply(Flag::Symbols(&last));
    q.apply(Flag::ImportUndefined);
    let mut allowed = q;
    allowed.apply(Flag::AllowUndefined);
    assert!(std::ptr::eq(q.resolve().unwrap_err(), last.as_str()));
    assert!(std::ptr::eq(allowed.resolve().unwrap_err(), last.as_str()));

    q.apply(Flag::Symbols("report-all"));
    allowed.apply(Flag::Symbols("report-all"));
    assert_eq!(q.resolve(), Ok(Policy { action: Action::Warn, import_undefined: true }));
    assert_eq!(allowed.resolve(), Ok(Policy { action: Action::Ignore, import_undefined: true }));
}

#[test]
fn empty_winner_retains_its_position() {
    let backing = String::from("ignore-all");
    let empty = &backing[4..4];
    let mut q = Requests::default();
    q.apply(Flag::Symbols(&backing));
    q.apply(Flag::Symbols(empty));
    assert!(std::ptr::eq(q.resolve().unwrap_err(), empty));
}
