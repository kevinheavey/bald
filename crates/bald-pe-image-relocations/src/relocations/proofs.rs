use super::{Pairs, Slots};

#[kani::proof]
#[kani::unwind(4)]
fn cache_survives_wrap_and_spill() {
    let (g, stale, a, b, c, probe): (u32, u32, u16, u16, u16, u16) = kani::any();
    kani::assume(g != 0 && stale != 0 && stale <= g && a != b && b != c && a != c);
    let old = Pairs { generation: stale, filled: 2, pairs: [(a, 123), (b, 234)] };
    let mut s = Slots { generation: g, pairs: vec![old, old], ..Default::default() };
    let new = s.start(1);
    assert!(new != 0 && s.pairs[0].find(new, probe).is_none());
    let cache = &mut s.pairs[0];
    assert!(cache.insert(new, a, 0));
    assert!(cache.insert(new, b, 1));
    assert!(!cache.insert(new, c, 2));
    let expect = if probe == a {
        Some(0)
    } else if probe == b {
        Some(1)
    } else {
        None
    };
    assert!(cache.find(new, probe) == expect);
    let after = s.start(2);
    assert!(s.pairs[0].find(after, probe).is_none() && s.pairs[1].find(after, probe).is_none());
}

// One symbol, four visits. This covers a hit on either slot and a
// repeated spill. Model the overflow map by its one observable entry
// (a second spill on the last visit can never be queried).
#[kani::proof]
#[kani::unwind(5)]
fn repeated_types_reuse_the_first_step() {
    let [a, b, c, d]: [u16; 4] = kani::any();
    let mut pairs = Pairs::default();
    let mut spill = None;
    let mut steps = 0u32;
    let mut visit = |kind| {
        let hit = pairs.find(1, kind).or_else(|| spill.and_then(|(key, at)| if key == kind { Some(at) } else { None }));
        let at = hit.unwrap_or_else(|| {
            let at = steps;
            if !pairs.insert(1, kind, at) {
                assert!(steps >= 2);
                spill = Some((kind, at));
            }
            steps += 1;
            at
        });
        (hit, at)
    };
    // Check against prior visits in order. Spelling out the four cases
    // keeps a second symbolic search over the prefix out of the proof.
    let (first, x) = visit(a);
    assert!(first.is_none());
    let (second, y) = visit(b);
    assert!(second == (b == a).then_some(x));
    let (third, z) = visit(c);
    assert!(third == (c == a).then_some(x).or((c == b).then_some(y)));
    let (fourth, _) = visit(d);
    assert!(fourth == (d == a).then_some(x).or((d == b).then_some(y)).or((d == c).then_some(z)));
}
