use super::{InputOffset, SectionDels};

#[kani::proof]
#[kani::unwind(4)]
fn align_interval_counts_only_surviving_bytes() {
    let (a, n, b, m): (u32, u32, u32, u32) = kani::any();
    let (first, second) = (u64::from(a), u64::from(b));
    let (mid, tail) = (first + u64::from(n), second + u64::from(m));
    kani::assume(mid <= second && tail <= u64::from(u32::MAX));
    let table = SectionDels::try_new(vec![(a, n), (b, m)]).unwrap();
    let (lo, hi): (u64, u64) = kani::any();
    kani::assume(lo <= hi);

    // Count the prefix in each kept region [0, first), [mid, second)
    // and [tail, infinity), independently of the deletion search.
    let kept = |x: u64| x.min(first) + x.min(second).saturating_sub(mid) + x.saturating_sub(tail);
    let start = table.remap_boundary(InputOffset(lo)).get();
    let end = table.remap_boundary(InputOffset(hi)).get();
    assert!(start == kept(lo));
    assert!(end == kept(hi));
    assert!(start <= end && end - start == kept(hi) - kept(lo));
    kani::cover!(
        first < lo && lo < mid && mid == second && second < hi && hi < tail && start == end,
        "endpoints inside adjacent deletions"
    );
    kani::cover!(lo < first && mid < second && tail < hi && n > 0 && m > 0, "interval spans both holes");
    kani::cover!(lo == hi && hi == u64::MAX, "empty final interval");
}
