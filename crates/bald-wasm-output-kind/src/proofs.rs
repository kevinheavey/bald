use super::{Conflict, Flag, OutputKind, Requests};

// Decode the public outcome into the history it implies. All eight histories
// are distinct, including the three ways an active PIE request can conflict.
fn history(requests: Requests) -> (bool, bool, bool) {
    match requests.resolve() {
        Ok(OutputKind::Executable) => (false, false, false),
        Ok(OutputKind::Pie) => (false, false, true),
        Ok(OutputKind::Shared) => (false, true, false),
        Ok(OutputKind::Relocatable) => (true, false, false),
        Ok(OutputKind::RelocatableShared) => (true, true, false),
        Err(Conflict::PieWithShared) => (false, true, true),
        Err(Conflict::PieWithRelocatable) => (true, false, true),
        Err(Conflict::PieWithBoth) => (true, true, true),
    }
}

#[kani::proof]
fn output_kind_induction() {
    assert_eq!(history(Requests::default()), (false, false, false));
    let mut requests = Requests { relocatable: kani::any(), shared: kani::any(), pie: kani::any() };
    let (had_relocatable, had_shared, had_pie) = history(requests);
    let flag = match kani::any::<u8>() {
        0 => Flag::Relocatable,
        1 => Flag::Shared,
        2 => Flag::Pie,
        _ => Flag::NoPie,
    };
    requests.apply(flag);
    let expected = (
        had_relocatable || matches!(flag, Flag::Relocatable),
        had_shared || matches!(flag, Flag::Shared),
        matches!(flag, Flag::Pie) || (had_pie && !matches!(flag, Flag::NoPie)),
    );
    assert_eq!(history(requests), expected);
    assert_eq!(requests.prefer_shared_libraries(), expected.1 || expected.2);
    if let Ok(kind) = requests.resolve() {
        assert_eq!(kind.relocatable(), expected.0);
        assert_eq!(kind.shared(), expected.1);
        assert_eq!(kind == OutputKind::Pie, expected.2);
        assert_eq!(kind.pic(), requests.prefer_shared_libraries());
    }
    kani::cover!(
        had_relocatable && had_shared && had_pie && requests.resolve() == Ok(OutputKind::RelocatableShared),
        "no-pie repairs both conflicts while retaining relocatable PIC output"
    );
}

// Equality of length and of every byte, without unwinding libc's memcmp.
fn same_text(actual: &str, expected: &str) {
    assert_eq!(actual.len(), expected.len());
    let at: usize = kani::any();
    if at < expected.len() {
        assert_eq!(actual.as_bytes()[at], expected.as_bytes()[at]);
    }
}

#[kani::proof]
fn output_kind_conflict_diagnostics() {
    let requests = Requests { relocatable: kani::any(), shared: kani::any(), pie: kani::any() };
    let limit: usize = kani::any();
    let result = requests.resolve();
    assert_eq!(result.is_err(), requests.pie && (requests.shared || requests.relocatable));
    if let Err(conflict) = result {
        let (first, second) = conflict.messages(limit);
        let shared = "-shared and -pie may not be used together";
        let relocatable = "-r and -pie may not be used together";
        same_text(first, if requests.shared { shared } else { relocatable });
        assert_eq!(second.is_some(), requests.relocatable && requests.shared);
        if let Some(second) = second {
            if limit == 1 {
                same_text(second, "too many errors emitted, stopping now (use -error-limit=0 to see all errors)");
            } else {
                same_text(second, relocatable);
            }
        }
        kani::cover!(limit == 0 && second.is_some(), "unlimited diagnostics report both PIE conflicts");
        kani::cover!(limit == 1 && second.is_some(), "a one-error limit reports truncation");
    }
}
