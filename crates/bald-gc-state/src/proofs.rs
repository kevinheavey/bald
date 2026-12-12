use bald_input_types::{ComdatGroup, SectionId};

// Project ObjectFile to exactly the two fields consumed by the ring builder.
// No decisions about the generated edges are stubbed.
pub(super) struct File<'a> {
    sections: [(); 4],
    comdat_groups: &'a [ComdatGroup<'a>],
}
type FileRef<'a> = &'a File<'a>;
include!("ring.rs");

#[kani::proof]
#[kani::unwind(5)]
fn generated_ring_visits_just_the_roots_group() {
    let order = kani::any::<[u8; 4]>();
    let [a, b, c, d] = order;
    kani::assume(a < 4 && b < 4 && c < 4 && d < 4);
    kani::assume(a != b && a != c && a != d && b != c && b != d && c != d);
    let members = order.map(|s| SectionId::from_u32(u32::from(s)));
    let split = kani::any_where(|s: &usize| (1..4).contains(s));
    let end = kani::any_where(|e: &usize| split < *e && *e <= 4);
    let group = |members| ComdatGroup { confirm: 0, members, sig_len: 1, shard: 0, comdat: true };
    let groups = [group(&members[..split]), group(&members[split..end])];
    let file = File { sections: [(); 4], comdat_groups: &groups };
    let links = group_ring(&&file);
    assert!(links.0.len() == 4);

    // Index roots by position in the permutation. This oracle builds sets
    // directly from the input partition, without constructing next pointers.
    let at = kani::any_where(|n: &usize| *n < 4);
    let root = usize::from(order[at]);
    if at >= end {
        assert!(links.next(members[at]).is_none());
        kani::cover!(end == 2, "outside both groups");
        return;
    }
    let (first, last) = if at < split { (0, split) } else { (split, end) };
    let mut expected = 0u8;
    for i in first..last {
        expected |= 1 << order[i];
    }
    let mut seen = 0u8;
    let mut cur = root;
    for _ in 0..3 {
        if seen & (1 << cur) != 0 {
            break;
        }
        seen |= 1 << cur;
        cur = links.next(SectionId::from_u32(cur as u32)).unwrap().index();
        assert!(cur < 4);
    }
    assert!(seen == expected);
    assert!(cur == root);
    kani::cover!(at >= split && last - first == 3, "long second group");
    kani::cover!(split == 2 && end == 4 && at < split, "two pairs");
    kani::cover!(last - first == 1, "singleton repeats itself");
}
