use super::first_missing_required;

#[kani::proof]
#[kani::unwind(6)]
fn gnu_required_symbol_occurrences() {
    let requests: [bool; 3] = kani::any();
    let present: [bool; 2] = kani::any();
    let count: usize = kani::any();
    kani::assume(count <= requests.len());
    let name = |b| if b { "b" } else { "a" };
    let actual =
        first_missing_required(requests[..count].iter().copied().map(name), |s| present[usize::from(s == "b")]);
    let mut reports = actual.into_iter();
    // GNU checks its list of requirements in reverse argument order. A repeated
    // requirement contributes another diagnostic even when the name is identical.
    for &request in requests[..count].iter().rev() {
        if !present[usize::from(request)] {
            assert_eq!(reports.next(), Some(name(request)));
        }
    }
    assert_eq!(reports.next(), None);
}
