use super::{LocalFunctions, find_local, record_local};

fn check(a: u32, b: u32, reverse: bool, again: Option<u32>, last: u32) {
    let mut locals = LocalFunctions::default();
    let mut rows = [("a", a), ("b", b)];
    if reverse {
        rows.swap(0, 1);
    }
    for (unit, body) in rows {
        record_local(&mut locals, unit, "f", body);
    }
    assert!(find_local(&locals, "a", "f") == Some(a));
    assert!(find_local(&locals, "b", "f") == Some(b));
    assert!(find_local(&locals, "c", "f").is_none());
    assert!(find_local(&locals, "a", "g").is_none());
    if let Some(other) = again {
        record_local(&mut locals, "a", "f", other);
    }
    let ambiguous = again.is_some_and(|other| other != a);
    assert!(find_local(&locals, "a", "f") == (!ambiguous).then_some(a));
    assert!(find_local(&locals, "b", "f") == Some(b));
    // These prefixes reach every populated state for a key: one unique
    // body or conflicting bodies. A further record cannot undo ambiguity.
    record_local(&mut locals, "a", "f", last);
    let unique = !ambiguous && last == a;
    assert!(find_local(&locals, "a", "f") == unique.then_some(a));
    assert!(find_local(&locals, "b", "f") == Some(b));
}

#[test]
fn real_map_distinguishes_unit_and_local_ambiguity() {
    check(4, 8, false, Some(9), 4);
    check(8, 4, true, None, 8);
}
