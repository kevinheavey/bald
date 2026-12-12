use super::{AllocatedRanges, isolated};

// Model the sorted, nonempty inputs of the sweep. The original section
// indices need not be in address order. The first range may enclose both
// others, so just comparing a range with its neighbours is insufficient.
#[kani::proof]
#[kani::unwind(4)]
fn isolation_and_point_counts() {
    let [a, b, c, x, y, z, target]: [u64; 7] = kani::any();
    kani::assume(a <= b && b <= c && a < x && b < y && c < z);
    let flags = isolated(&[(a, x, 2), (b, y, 0), (c, z, 1)], 3);
    let ab = a < y && b < x;
    let ac = a < z && c < x;
    let bc = b < z && c < y;
    assert!(flags[2] == !(ab || ac));
    assert!(flags[0] == !(ab || bc));
    assert!(flags[1] == !(ac || bc));

    let lo = x.min(y).min(z);
    let hi = x.max(y).max(z);
    let mid = x.min(y).max(x.max(y).min(z));
    let index = AllocatedRanges { starts: vec![a, b, c], ends: vec![lo, mid, hi], isolated: flags };
    let count =
        u8::from((a..x).contains(&target)) + u8::from((b..y).contains(&target)) + u8::from((c..z).contains(&target));
    assert!(index.unique(target) == (count == 1));
}

// Supply the two sorted endpoint lists directly to avoid modelling
// general-purpose sorting. The source may be either of the two ranges.
#[cfg(test)]
#[kani::proof]
#[kani::unwind(3)]
fn local_target_requires_exactly_one_allocated_owner() {
    use bald_elf_types::SHF_ALLOC;
    use bald_layout_merge_types::OutputSectionId;
    let [a, b, size, other_size, target]: [u64; 5] = kani::any();
    let end = a.saturating_add(size);
    let other_end = b.saturating_add(other_size);
    kani::assume(a < end && b < other_end);
    let source = bald_test_support_output_section::section(b"", SHF_ALLOC, 1, size, 1, a);
    let ranges = if a <= b { [(a, end, 0), (b, other_end, 1)] } else { [(b, other_end, 1), (a, end, 0)] };
    let index = AllocatedRanges {
        starts: vec![a.min(b), a.max(b)],
        ends: vec![end.min(other_end), end.max(other_end)],
        isolated: isolated(&ranges, 2),
    };
    // A saturated exclusive end excludes the address ceiling itself.
    let contains =
        |start: u64, len: u64| target != u64::MAX && target.checked_sub(start).is_some_and(|delta| delta < len);
    let unique = contains(a, size) && !contains(b, other_size);
    let actual = index.local_target_offset(OutputSectionId::from_usize_unchecked(0), &source, target);
    assert!(actual == unique.then(|| target - a));
}
