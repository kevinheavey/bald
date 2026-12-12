#![expect(unused_variables, reason = "section names and formatting arguments are projected out")]
use super::{Region, spent};

// The decision depends on whether failures are recorded, never on their
// wording. Preserve all placement, exhaustion and rejection branches while
// dropping the diagnostic formatter and dynamic error payload.
type Result<T> = std::result::Result<T, ()>;
// A byte stands for one recorded diagnostic, even for repeated overflow.
type String = u8;
mod bald_error {
    pub fn invalid_invocation(_: u8) {}
}
macro_rules! format {
    ($($args:tt)*) => {
        1u8
    };
}
include!("checks.rs");

// Two consecutive outputs sharing a region. Address-space overflow is a
// separate placement error, so only representable output endpoints enter
// the region check. A region's own upper bound need not fit in u64.
#[kani::proof]
#[kani::unwind(4)]
fn relaxed_placements_use_only_final_extents() {
    let (origin, length, first, second, removed): (u64, u64, u64, u64, u64) = kani::any();
    let full = u128::from(origin) + u128::from(first) + u128::from(second);
    let limit = u128::from(origin) + u128::from(length);
    kani::assume(full <= u128::from(u64::MAX) && removed <= first);
    let lld: bool = kani::any();
    let shrink = if kani::any() { removed } else { 0 };
    let mut region = Region { name: Default::default(), origin, length, cursor: origin };
    let mut checks = RegionChecks::default();
    for size in [first - shrink, second] {
        let start = region.cursor;
        let placement = checks.place(&mut region, 0, b"", (start, size), (true, false, lld));
        assert!(placement.is_ok());
    }
    let end = full - u128::from(shrink);
    assert!(u128::from(region.cursor) == end);
    let regions = [region];
    assert!(checks.finish(&regions, true).is_ok());
    let usage = spent(&regions);
    assert!(usage.len() == 1 && usage[0].origin == origin && usage[0].length == length);
    assert!(u128::from(usage[0].used) + u128::from(origin) == end);
    let result = check_spent(&usage);
    assert!(result.is_ok() == (end <= limit));
    kani::cover!(shrink != 0 && end == limit && second != 0, "deletion removes provisional overflow exactly");
    kani::cover!(shrink != 0 && end == limit + 1, "one byte over after deletion");
    kani::cover!(lld && limit > u128::from(u64::MAX), "region end above address space");
}
