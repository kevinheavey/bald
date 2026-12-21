use super::{Operand, Requests};

// Lean checks spelling equality. Also verify that a replacement keeps
// the exact input borrow, even when every token has the same contents.
#[test]
fn memory_operand_transition() {
    for mask in 0_u8..32 {
        for event in 0..5 {
            check_transition(std::array::from_fn(|i| mask & (1 << i) != 0), mask & 16 != 0, event);
        }
    }
}

fn check_transition(present: [bool; 4], fixed: bool, event: u8) {
    let texts: [String; 5] = std::array::from_fn(|_| "x".to_owned());
    let old = std::array::from_fn(|i| present[i].then_some(texts[i].as_str()));
    let mut requests = Requests { operands: old, fixed };
    let value = texts[4].as_str();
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
