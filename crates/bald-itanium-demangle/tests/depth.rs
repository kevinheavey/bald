use bald_itanium_demangle::{demangle, demangle_llvm};

fn nested(depth: usize) -> Vec<u8> {
    format!("_ZN1BI{}i{}E1gEv", "1AI".repeat(depth), "E".repeat(depth)).into_bytes()
}

#[test]
fn deep_templates_match_libibertys_complete_spelling() {
    for depth in [120, 127, 128, 250, 500] {
        let expected = format!("B<{}int>{}::g()", "A<".repeat(depth), " >".repeat(depth));
        assert_eq!(demangle(&nested(depth)).as_deref(), Some(expected.as_str()), "depth {depth}");
        assert!(demangle_llvm(&nested(depth)).is_some(), "LLVM depth {depth}");
    }
}

#[test]
fn deep_retry_is_safe_on_a_small_worker_stack_and_still_bounded() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            assert!(demangle(&nested(250)).is_some());
            assert!(demangle(&nested(10_000)).is_none());
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Each level of these names doubles the paths through it.
#[test]
fn repeated_work_is_bounded() {
    // GNU ld reads a conversion operator's template arguments twice.
    let conversion = |depth: usize| format!("_ZN1Acv{}i{}Ev", "T_I".repeat(depth), "E".repeat(depth)).into_bytes();
    assert_eq!(demangle(b"_ZN1AcvT_IiEEv").as_deref(), Some("A::operator int<int>()"));
    assert_eq!(demangle(&conversion(60)), None);
    // With arguments left for the operator, every level's are its own.
    for depth in [1, 3, 60, 200] {
        let name = format!("_ZN1Acv{}i{}IiEEvv", "T_I".repeat(depth), "E".repeat(depth));
        let expected = format!("A::operator int<int{}><int>(void, void)", ", int".repeat(depth - 1));
        assert_eq!(demangle(name.as_bytes()).as_deref(), Some(expected.as_str()), "depth {depth}");
    }
    // A pack expansion over a type each level of which uses the last twice.
    let digit = |n: usize| char::from(b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"[n]).to_string();
    let seq = |n: usize| if n < 36 { digit(n) } else { digit(n / 36) + &digit(n % 36) };
    let doubled = |depth: usize| {
        let uses: String = (depth..2 * depth - 1).map(|at| format!("S{}_E", seq(at - 1))).collect();
        format!("_Z1fDp{}iiE{uses}", "1AI".repeat(depth))
    };
    assert_eq!(demangle(doubled(2).as_bytes()).as_deref(), Some("f((A<A<int, int>, A<int, int> >)...)"));
    // Too long to spell, and soon known not to name a pack.
    assert_eq!(demangle(doubled(60).as_bytes()), None);
}
