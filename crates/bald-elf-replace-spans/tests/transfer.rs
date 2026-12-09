#![cfg(kani)]
use bald_elf_replace_spans::ranges_overlap;

#[kani::proof]
fn exclusive_entries_cannot_share_a_byte_with_another_owner() {
    let (a, size_a, b, size_b): (u64, u64, u64, u64) = kani::any();
    let shares = ranges_overlap((a, size_a), (b, size_b));
    let end_a = u128::from(a) + u128::from(size_a);
    let end_b = u128::from(b) + u128::from(size_b);
    let inside = |p: u64| p >= a && u128::from(p) < end_a && p >= b && u128::from(p) < end_b;
    let arbitrary: u64 = kani::any();
    assert!(!inside(arbitrary) || shares);
    assert!(!shares || inside(a.max(b)));
    kani::cover!(!shares && size_a > 0 && size_b > 0 && end_a == u128::from(b), "adjacent entries");
    kani::cover!(shares && a.max(b) == u64::MAX, "both owners claim the last address");
}
