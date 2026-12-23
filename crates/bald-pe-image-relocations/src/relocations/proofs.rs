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

// Up to three arbitrary disjoint deferred sections in any job order. Their
// boundaries cannot split the first-pass fields at 1..3 and 4..6.
#[kani::proof]
#[kani::unwind(4)]
fn deferred_section_sentinels_count_reloc_once() {
    use bald_pe_image_section_layout::next_section_number;
    use bald_pe_relocation_routing::absolute_section_number;

    let count: usize = kani::any();
    let reloc: bool = kani::any();
    let maximum = usize::from(u16::MAX);
    if count != 0 {
        let Ok(number) = next_section_number(count - 1) else {
            assert!(count > maximum);
            kani::cover!(count == maximum + 1, "initial layout rejects too many sections");
            return;
        };
        assert!(usize::from(number) == count);
    }
    if reloc {
        let Ok(number) = next_section_number(count) else {
            assert!(count == maximum);
            kani::cover!(count == maximum, "no room for the relocation header");
            return;
        };
        assert!(usize::from(number) == count + 1);
    }
    let total = count + usize::from(reloc);
    assert!(total <= maximum);
    let rtype = if kani::any() { 10 } else { 13 };
    let provisional = absolute_section_number(count, rtype).unwrap().to_le_bytes();
    let rewritten_value = absolute_section_number(total, rtype).unwrap().to_le_bytes();
    // The 16-bit sentinel, unlike the header count, wraps at 65536.
    let final_value = ((total + 1) as u16).to_le_bytes();

    let boundary = || {
        let n: usize = kani::any();
        kani::assume(n <= 7 && n != 2 && n != 5);
        n
    };
    let mut ranges = [boundary()..boundary(), boundary()..boundary(), boundary()..boundary()];
    let jobs: usize = kani::any();
    kani::assume(jobs <= ranges.len());
    let rewritten = &ranges[..jobs];
    let (mut left, mut right) = (false, false);
    for (index, job) in rewritten.iter().enumerate() {
        kani::assume(!job.is_empty());
        for prior in &rewritten[..index] {
            kani::assume(prior.end <= job.start || job.end <= prior.start);
        }
        left |= job.contains(&1);
        right |= job.contains(&4);
    }
    let reversed = jobs == 2 && rewritten[0].start == 4 && rewritten[1].end == 4;
    let middle_last = jobs == 3 && rewritten[0].start > rewritten[2].start && rewritten[1].start < rewritten[2].start;
    let [x, y] = if left { rewritten_value } else { provisional };
    let [z, w] = if right { rewritten_value } else { provisional };
    let [p, q, r]: [u8; 3] = kani::any();
    let mut file = [p, x, y, q, z, w, r];
    let mut sites = vec![4, 1];
    // Fixed slice lengths keep the large-input sort paths out of the proof.
    match jobs {
        0 => super::discard_rewritten(&mut sites, &mut []),
        1 => super::discard_rewritten(&mut sites, &mut ranges[..1]),
        2 => super::discard_rewritten(&mut sites, &mut ranges[..2]),
        _ => super::discard_rewritten(&mut sites, &mut ranges),
    }
    bald_pe_fast_reloc::finish_absolute_sections(&mut file, &sites, reloc);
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
    kani::cover!(reloc && middle_last && left && right, "middle section rewritten last");
    kani::cover!(reloc && total == maximum && left && !right, "sentinel wraps on rewrite and increment");
    kani::cover!(!reloc && count == maximum && jobs == 0, "maximum count without relocations");
    kani::cover!(reloc && reversed && !left, "adjacent reversed jobs rewrite only the right field");
    kani::cover!(reloc && left && right, "both fields final");
    kani::cover!(reloc && !left && !right, "both fields provisional");
    kani::cover!(!reloc && left && !right, "no base relocation header");
}
