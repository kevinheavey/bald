use super::{satisfied, visit_missing};
use bald_global_record::{Definition, DynamicSource};

#[kani::proof]
#[kani::unwind(6)]
fn gnu_required_symbol_occurrences() {
    let requests: [bool; 3] = kani::any();
    // A regular definition wins here; otherwise a dynamic candidate only
    // satisfies a requirement if a retained input exports that name.
    let regular: [bool; 2] = kani::any();
    let exports: [[bool; 2]; 2] = kani::any();
    let retained: [bool; 2] = kani::any();
    let expected = |i: usize| regular[i] || (retained[0] && exports[0][i]) || (retained[1] && exports[1][i]);

    let count: usize = kani::any();
    kani::assume(count <= requests.len());
    let name = |b| if b { "b" } else { "a" };
    let keep: bool = kani::any();
    let mut recorded = [None; 3];
    let mut count_reported = 0;
    let accepted = visit_missing(
        requests[..count].iter().copied().map(name),
        |s| {
            let i = usize::from(s == "b");
            let def = if regular[i] {
                Some(Definition::Common { size: 4, align: 4 })
            } else if exports.iter().any(|dso| dso[i]) {
                Some(Definition::Dynamic { source: DynamicSource::UNRESOLVED, sym_type: 0, size: 0, weak: false })
            } else if kani::any() {
                Some(Definition::WeakUndef)
            } else {
                None
            };
            satisfied(def, || retained.iter().zip(&exports).any(|(&used, names)| used && names[i]))
        },
        keep,
        |s| {
            recorded[count_reported] = Some(s);
            count_reported += 1;
        },
    );
    let mut reports = recorded[..count_reported].iter().copied().flatten();
    // GNU checks its list of requirements in reverse argument order. A repeated
    // requirement contributes another diagnostic even when the name is identical.
    for &request in requests[..count].iter().rev() {
        if !expected(usize::from(request)) {
            assert_eq!(reports.next(), Some(name(request)));
        }
    }
    assert_eq!(reports.next(), None);
    assert_eq!(accepted, keep || requests[..count].iter().all(|&r| expected(usize::from(r))));
    kani::cover!(
        accepted && count_reported == 3 && requests[0] != requests[1],
        "forced output with repeated missing requirements"
    );
}
