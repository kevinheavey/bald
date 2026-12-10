#![cfg(kani)]

use bald_args_diagnostics::input_errors::{Terminal, finish};

#[kani::proof]
#[kani::unwind(10)]
fn elf_input_errors_keep_command_order_and_only_limit_a_nonempty_suffix() {
    let failed: [bool; 8] = kani::any();
    let limit: usize = kani::any();
    let mut reported = [false; 8];
    let mut previous = None;
    let mut examined = 0;
    let groups = failed.iter().enumerate().map(|(index, &bad)| {
        examined += 1;
        if bad { Err(index) } else { Ok(()) }
    });
    let last = finish(groups, limit, |&index| {
        assert!(failed[index]);
        assert!(previous.is_none_or(|last| last < index));
        reported[index] = true;
        previous = Some(index);
    });
    let count = failed.iter().filter(|&&bad| bad).count();
    let truncated = limit > 0 && count > limit;
    let mut rank = 0;
    for (index, &bad) in failed.iter().enumerate() {
        if bad {
            rank += 1;
        }
        let visible = bad && (!truncated || rank <= limit);
        let returned = matches!(last, Some(Terminal::Error(tail)) if tail == index);
        assert_eq!(reported[index] || returned, visible);
        assert!(!(reported[index] && returned));
        if visible && rank == count {
            assert!(returned);
        }
        if truncated && bad && rank == limit {
            assert!(matches!(last, Some(Terminal::LimitAfter(tail)) if tail == index));
        }
        if truncated && bad && rank == limit + 1 {
            assert_eq!(examined, index + 1);
        }
    }
    assert_eq!(last.is_none(), count == 0);
    assert_eq!(matches!(last, Some(Terminal::LimitAfter(_))), truncated);
    if !truncated {
        assert_eq!(examined, failed.len());
    }
    kani::cover!(count == 0, "all inputs succeed");
    kani::cover!(count == 3 && limit == 3, "the final real error exactly fills the budget");
    kani::cover!(
        truncated && limit == 2 && !failed[0] && !failed[3],
        "two ordered failures are followed by a truncation notice"
    );
}
