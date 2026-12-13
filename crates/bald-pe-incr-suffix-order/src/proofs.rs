use super::{Run, begin, fits, widen};

fn span(owner: u32) -> super::Span {
    let (start, end) = kani::any();
    kani::assume(start <= end);
    (owner, start, end)
}

// Two contributors share a suffix. Replacing one can shrink either end
// of its envelope, and replacing both must remove the constraint entirely.
#[kani::proof]
#[kani::unwind(5)]
fn after_removal_fits_agrees_with_every_retained_contribution() {
    let a = span(0);
    let b = span(1);
    let c = span(2);
    kani::assume(a.2 <= c.1 && b.2 <= c.1);
    let mut runs =
        super::Runs(vec![Run::from_parts(1, b"x", b"a", vec![a, b]), Run::from_parts(1, b"x", b"z", vec![c])]);
    let remove: [bool; 3] = kani::any();
    begin(&mut runs, |owner| remove[owner as usize]);
    // Check compaction as well as the placement decision. In particular,
    // deleting just the first owner moves the second into its slot.
    let lower = &runs.0[0];
    let upper = &runs.0[1];
    let (owners, bounds): (&[_], _) = match (remove[0], remove[1]) {
        (true, true) => (&[], None),
        (false, true) => (&[a], Some((a.1, a.2))),
        (true, false) => (&[b], Some((b.1, b.2))),
        (false, false) => (&[a, b], Some((a.1.min(b.1), a.2.max(b.2)))),
    };
    assert_eq!(lower.spans.as_slice(), owners);
    assert_eq!(lower.bounds, bounds);
    assert_eq!(upper.spans.as_slice(), if remove[2] { &[][..] } else { std::slice::from_ref(&c) });
    assert_eq!(upper.bounds, (!remove[2]).then_some((c.1, c.2)));

    let (_, lo, hi) = span(3);
    let out = kani::any();
    let ok = fits(&runs, out, (b"x$m", 0), lo, hi - lo);
    let expected = (remove[0] || a.2 <= lo) && (remove[1] || b.2 <= lo) && (remove[2] || hi <= c.1);
    assert_eq!(ok, out != 1 || expected);
    kani::cover!(out == 1 && !ok && remove[0] && !remove[1] && remove[2], "the moved owner still blocks");
    kani::cover!(
        out == 1 && ok && a.2 > lo && !remove[1] && !remove[2],
        "retiring only the outer contributor makes room"
    );
    kani::cover!(out == 1 && !ok && remove[0] && remove[1], "upper marker still blocks placement");
}

// A patch may give an existing owner another section of this suffix,
// or introduce an owner before, between or after the existing two.
#[kani::proof]
#[kani::unwind(4)]
fn widening_a_run_keeps_one_sorted_envelope_per_owner() {
    let a = span(1);
    let b = span(3);
    let c = span(kani::any());
    let mut spans = Vec::with_capacity(3);
    spans.push(a);
    spans.push(b);
    widen(&mut spans, c.0, c.1, c.2);
    let existing = c.0 == 1 || c.0 == 3;
    assert_eq!(spans.len(), if existing { 2 } else { 3 });
    assert!(spans[0].0 < spans[1].0);
    if !existing {
        assert!(spans[1].0 < spans[2].0);
    }
    let owner: u32 = kani::any();
    let actual = spans.iter().find(|s| s.0 == owner).copied();
    let old = match owner {
        1 => Some(a),
        3 => Some(b),
        _ => None,
    };
    let expected = if owner != c.0 { old } else { Some(old.map_or(c, |s| (owner, c.1.min(s.1), c.2.max(s.2)))) };
    assert_eq!(actual, expected);
    kani::cover!(c.0 == 2 && spans[1] == c, "a new owner joins the middle of a suffix run");
    kani::cover!(c.0 == 1 && c.1 < a.1 && a.2 < c.2, "both ends of an existing contribution expand");
}
