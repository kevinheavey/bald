use super::{Operand, Requests};

// Verify the transition independently of numeric conversion. A request can
// distinguish the four prior strings, a missing operand, and the new string.
#[kani::proof]
#[kani::unwind(6)]
fn memory_operand_transition() {
    let present: [bool; 4] = kani::any();
    let old = [
        present[0].then_some("heap"),
        present[1].then_some("initial"),
        present[2].then_some("maximum"),
        present[3].then_some("page"),
    ];
    let fixed = kani::any();
    let mut requests = Requests { operands: old, fixed };
    let event: u8 = kani::any_where(|n| *n < 5);
    let value = "next";
    match event {
        0 => requests.set(Operand::InitialHeap, value),
        1 => requests.set(Operand::InitialMemory, value),
        2 => requests.set(Operand::MaxMemory, value),
        3 => requests.set(Operand::PageSize, value),
        _ => requests.fix_maximum(),
    }
    assert_eq!(requests.fixed, fixed || event == 4);
    for (index, previous) in old.into_iter().enumerate() {
        let expected = if usize::from(event) == index { Some(value) } else { previous };
        // Each token is stored verbatim. Pointer identity also checks that
        // updating a different slot leaves the original borrowed token intact.
        assert!(match (requests.operands[index], expected) {
            (Some(actual), Some(expected)) => std::ptr::eq(actual, expected),
            (None, None) => true,
            _ => false,
        });
    }
}
