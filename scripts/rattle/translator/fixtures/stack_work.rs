//! Drive the translated library with borrowed caller state and distinct worker stacks.
use bald_stack_work::{Budget, run};
use std::sync::Arc;

fn exercise<const BYTES: usize>(depth: u32) {
    let mut budget = Budget::new::<8>();
    let mut entered = 0;
    let reached = run::<_, BYTES>(|| {
        while entered < depth {
            entered += 1;
            if !budget.enter() {
                break;
            }
        }
        let reached = entered;
        while entered != 0 {
            budget.leave();
            entered -= 1;
        }
        reached
    })
    .unwrap();
    assert_eq!(entered, 0);
    assert_eq!(reached, depth.min(9));
    assert_eq!(budget.exhausted(), depth > 8);
    budget.enlarge::<16>();
    for _ in 0..16 {
        assert!(budget.enter());
    }
    assert!(!budget.enter());
    assert!(budget.exhausted());
    println!("{} {} {} {}", BYTES, depth, reached, entered);
}

fn main() {
    // More than the entire x86-64 user address space. The closure's captured
    // reference must be released even though the closure never runs.
    const TOO_LARGE: usize = 1 << 62;
    let original = Arc::new(7u32);
    let captured = Arc::clone(&original);
    let refused = run::<_, TOO_LARGE>(move || *captured);
    assert!(refused.is_err());
    assert_eq!(Arc::strong_count(&original), 1);
    println!("refused {}", Arc::strong_count(&original));
    for depth in 0..=17 {
        exercise::<2097152>(depth);
        exercise::<4194304>(depth);
        exercise::<8388608>(depth);
    }
}
