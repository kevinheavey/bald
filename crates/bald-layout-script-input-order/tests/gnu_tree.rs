use bald_layout_script_input_order::{compare_sections, is_total, tree_order};
use bald_script_sort_kind::SortKind;

/// GNU ld compares numbered names by number and others by name, which is an
/// order only of some names.
#[test]
fn names_with_a_total_order_need_no_tree() {
    let all: [&[u8]; 9] = [
        b".init_array",
        b".init_array.foo",
        b".init_array.00100",
        b".init_array.00200",
        b".init_array.1000",
        b".init_array.200",
        b".ctors.100",
        b".ctors.65000",
        b".a",
    ];
    let mut state = 1u64;
    let mut random = |below: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (state >> 33) as usize % below
    };
    let mut totals = 0;
    for round in 0..20_000 {
        let kind = [SortKind::ByInitPriority, SortKind::ByInitPriorityReverse][round % 2];
        let mut tree: Vec<_> = (0..1 + random(8)).map(|at| (all[random(all.len())], at)).collect();
        if !is_total(kind, tree.iter().map(|&(name, _)| name)) {
            continue;
        }
        totals += 1;
        let compare = |a: &(&[u8], usize), b: &(&[u8], usize)| compare_sections(kind, (a.0, 1), (b.0, 1));
        let mut sorted = tree.clone();
        sorted.sort_by(compare);
        tree_order(&mut tree, compare);
        assert_eq!(tree, sorted);
    }
    assert!((2_000..18_000).contains(&totals), "{totals}");
    let mixed: [&[u8]; 3] = [b".init_array.200", b".init_array.1000", b".init_array.foo"];
    assert!(!is_total(SortKind::ByInitPriority, mixed.into_iter()));
    assert!(is_total(SortKind::ByName, mixed.into_iter()));
}
