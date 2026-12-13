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

// Two names impose an order exactly when their common prefix contains
// a dollar. Comparing the complete byte strings then gives suffix order
// without splitting either one. Four arbitrary bytes per name include
// zero bytes, ungrouped names, empty suffixes and additional dollars.
#[kani::proof]
#[kani::unwind(5)]
fn replacement_respects_whole_name_order() {
    let (a, b): ([u8; 4], [u8; 4]) = kani::any();
    let (m, n): (usize, usize) = kani::any();
    kani::assume(m <= a.len() && n <= b.len());
    let (old, new) = (&a[..m], &b[..n]);
    let prior = span(0);
    let (_, start, end) = span(1);
    let (remove, out, flags): (bool, u32, u32) = kani::any();
    let parts = super::ordered(old, 0);
    assert_eq!(parts.is_some(), old.contains(&b'$'));
    let Some(parts) = parts else { return };
    // Start with one run after the owner filtering proved above.
    let spans = if remove { Vec::new() } else { vec![prior] };
    let runs = super::Runs(vec![Run::new(1, parts, spans)]);
    let ok = fits(&runs, out, (new, flags), start, end - start);

    let mut grouped = false;
    let mut order = m.cmp(&n);
    for i in 0..m.min(n) {
        if a[i] != b[i] {
            order = a[i].cmp(&b[i]);
            break;
        }
        grouped |= a[i] == b'$';
    }
    // COMDAT code is exempt. The .pdata family exceeds this bound.
    let related = grouped && out == 1 && flags & 0x1020 != 0x1020;
    let applies = related && !remove;
    let ordered = match order {
        std::cmp::Ordering::Less => prior.2 <= start,
        std::cmp::Ordering::Greater => end <= prior.1,
        std::cmp::Ordering::Equal => true,
    };
    let expected = !applies || ordered;
    assert!(ok == expected);
    kani::cover!(
        applies && !ok && n == 4 && b[1] == b'$' && b[3] == b'$' && order.is_lt(),
        "nested suffix blocked by a lower marker"
    );
    kani::cover!(applies && !ok && order.is_gt(), "upper marker blocks replacement");
    kani::cover!(applies && ok && order.is_eq(), "equal suffixes impose no order");
    kani::cover!(remove && related && !ordered && ok, "removing a run frees its old slot");
    kani::cover!(n == 4 && !new.contains(&b'$') && ok, "ungrouped name");
}

// Check the full short-name field separately. The namespace must be
// dollar-free, and joining it with the separator and suffix must recover
// every byte of the original name, including a second separator.
#[kani::proof]
#[kani::unwind(9)]
fn short_name_recovers_every_suffix_byte() {
    let (bytes, len, flags): ([u8; 8], usize, u32) = kani::any();
    kani::assume(len <= bytes.len());
    let name = &bytes[..len];
    let exception = matches!(name, [b'.', b'p', b'd', b'a', b't', b'a', b'$' | b'.', ..]);
    let eligible = name.contains(&b'$') && !exception && flags & 0x1020 != 0x1020;
    let parsed = super::ordered(name, flags);
    assert_eq!(parsed.is_some(), eligible);
    if let Some(parts) = parsed {
        let base = parts.namespace().bytes();
        let suffix = parts.suffix().bytes();
        assert!(!base.contains(&b'$'));
        assert_eq!(base, &name[..base.len()]);
        assert_eq!(name[base.len()], b'$');
        assert_eq!(suffix, &name[base.len() + 1..]);
        kani::cover!(suffix.is_empty(), "empty suffix");
        kani::cover!(len == 8 && bytes[0] == 0xff && suffix.contains(&b'$'), "non-UTF8 nested name");
    }
    kani::cover!(exception && name.contains(&b'$') && !eligible, "grouped exception table");
}
