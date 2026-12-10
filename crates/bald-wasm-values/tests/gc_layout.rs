#![cfg(kani)]
#![feature(allocator_api)]

use bald_wasm_values::reachable::Reachable;
use std::alloc::{AllocError, Global, Layout};
use std::ptr::NonNull;

// Materialization reserves space for every live position before writing.
// This trap makes any attempted allocator growth a failed proof obligation.
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_growth(_: &Global, _: NonNull<u8>, _: Layout, _: Layout) -> Result<NonNull<[u8]>, AllocError> {
    panic!("materializing this bitmap required a larger allocation")
}

fn check_layout<const COUNT: usize>() {
    let width = 65 + usize::from(kani::any::<u8>() & 63);
    let low = usize::from(kani::any::<u8>() & 63);
    let high = 64 + usize::from(kani::any::<u8>() & 63);
    kani::assume(high < width);
    let has_low: bool = kani::any();
    let has_high: bool = kani::any();
    let late = usize::from(kani::any::<u8>());
    kani::assume(late < width);
    let duplicate = (has_low && late == low) || (has_high && late == high);
    kani::assume(usize::from(has_low) + usize::from(has_high) + usize::from(!duplicate) == COUNT);
    let mut live =
        Reachable::from_bits(vec![(0, width)], vec![u64::from(has_low) << low, u64::from(has_high) << (high - 64)]);
    assert_eq!(live.insert((0, late)), !duplicate);
    assert!(!live.insert((0, late)));
    let query = kani::any::<usize>();
    let reported = live.contains(&(0, query));
    assert_eq!(reported, query == late || (has_low && query == low) || (has_high && query == high));

    // Prove the constructor and inserts computed this case's count. Giving
    // the allocator that proven constant keeps its backing array concrete.
    let Reachable::Bits { rows, words, count } = live else { unreachable!() };
    assert_eq!(count, COUNT);
    let positions = Reachable::Bits { rows, words, count: COUNT }.into_sorted_positions();
    assert_eq!(positions.len(), COUNT);
    // Each live function's rank is the number of distinct live functions
    // with smaller indices. This oracle never enumerates bitmap words.
    let rank = |column| {
        usize::from(has_low && low < column)
            + usize::from(has_high && high < column)
            + usize::from(!duplicate && late < column)
    };
    assert_eq!(positions[rank(late)], (0, late));
    if has_low {
        assert_eq!(positions[rank(low)], (0, low));
    }
    if has_high {
        assert_eq!(positions[rank(high)], (0, high));
    }
    assert_eq!(reported, positions.get(rank(query)) == Some(&(0, query)));
    let witness = match COUNT {
        1 => !has_low && !has_high && late == 64 && reported,
        2 => has_low && low == 63 && has_high && high == 64 && duplicate && width == 65,
        3 => width == 66 && has_high && high == 65 && late == 64 && has_low,
        _ => unreachable!(),
    };
    kani::cover!(witness);
}

#[kani::proof]
#[kani::stub(<std::alloc::Global as std::alloc::Allocator>::grow, unexpected_growth)]
#[kani::unwind(3)]
fn multiword_layout_with_one_live_function() {
    check_layout::<1>();
}

#[kani::proof]
#[kani::stub(<std::alloc::Global as std::alloc::Allocator>::grow, unexpected_growth)]
#[kani::unwind(3)]
fn multiword_layout_with_two_live_functions() {
    check_layout::<2>();
}

#[kani::proof]
#[kani::stub(<std::alloc::Global as std::alloc::Allocator>::grow, unexpected_growth)]
#[kani::unwind(3)]
fn multiword_layout_with_three_live_functions() {
    check_layout::<3>();
}
