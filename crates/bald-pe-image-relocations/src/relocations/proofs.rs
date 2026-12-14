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

// Two arbitrary disjoint deferred sections in either job order. Their
// boundaries cannot split the first-pass fields at 1..3 and 4..6.
#[kani::proof]
#[kani::unwind(4)]
fn deferred_section_sentinels_count_reloc_once() {
    let boundary = || {
        let n: usize = kani::any();
        kani::assume(n <= 7 && n != 2 && n != 5);
        n
    };
    let mut rewritten = [boundary()..boundary(), boundary()..boundary()];
    let [a, b] = &rewritten;
    kani::assume(!a.is_empty() && !b.is_empty() && (a.end <= b.start || b.end <= a.start));
    let left = a.contains(&1) || b.contains(&1);
    let right = a.contains(&4) || b.contains(&4);
    let reversed = a.start == 4 && b.end == 4;
    let count: u16 = kani::any();
    let reloc: bool = kani::any();
    kani::assume(count > 0 && count <= u16::MAX - 2);
    let provisional = (count + 1).to_le_bytes();
    let final_value = (count + 1 + u16::from(reloc)).to_le_bytes();
    let [x, y] = if left { final_value } else { provisional };
    let [z, w] = if right { final_value } else { provisional };
    let [p, q, r]: [u8; 3] = kani::any();
    let mut file = [p, x, y, q, z, w, r];
    let mut sites = vec![4, 1];
    super::discard_rewritten(&mut sites, &mut rewritten);
    super::finish_absolute_sections(&mut file, &sites, reloc);
    assert!([file[1], file[2]] == final_value);
    assert!([file[4], file[5]] == final_value);
    assert!(file[0] == p && file[3] == q && file[6] == r);
    assert!(sites.len() == usize::from(!left) + usize::from(!right));
    if !left {
        assert!(sites[usize::from(!right)] == 1);
    }
    if !right {
        assert!(sites[0] == 4);
    }
    kani::cover!(reloc && reversed && !left, "adjacent reversed jobs rewrite only the right field");
    kani::cover!(reloc && left && right, "both fields final");
    kani::cover!(reloc && !left && !right, "both fields provisional");
    kani::cover!(!reloc && left && !right, "no base relocation header");
}
