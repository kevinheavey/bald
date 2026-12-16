#![cfg(kani)]

use bald_args_diagnostics::input_errors::{Terminal, finish};

// Eight input results and one final iterator check.
#[kani::proof]
#[kani::unwind(9)]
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

// Five inputs plus one option error can fill all six report slots.
#[kani::proof]
#[kani::unwind(7)]
fn rejected_elf_options_share_the_input_budget_in_argv_order() {
    use bald_args_diagnostics::input_errors::{OptionError, finish_rejected};

    const N: usize = 5;
    const OPTION: u8 = N as u8;
    // Two ordinary inputs and three donors. Sorted boundaries allow all ten
    // interleavings, including several donors before or after the same file.
    let [a, b, c]: [u8; 3] = kani::any();
    kani::assume(a <= b && b <= c && c <= 2);
    let failed: [bool; N] = kani::any();
    let early: bool = kani::any();
    let limit: usize = kani::any();
    let result = |position: u8| if failed[usize::from(position)] { Err(position) } else { Ok(()) };
    let first = u8::from(a == 0) + u8::from(b == 0) + u8::from(c == 0);
    let second = 1 + u8::from(a <= 1) + u8::from(b <= 1) + u8::from(c <= 1);
    let inputs = [result(first), result(second)].into_iter();
    let donors =
        [(usize::from(a), result(a)), (usize::from(b), result(1 + b)), (usize::from(c), result(2 + c))].into_iter();
    let option = if early { OptionError::BeforeInputs(OPTION) } else { OptionError::AfterInputs(OPTION) };
    let mut emitted = [u8::MAX; N + 1];
    let mut count = 0;
    let terminal = finish_rejected(option, inputs, donors, limit, |&id| {
        emitted[count] = id;
        count += 1;
    });
    let truncated = match terminal {
        Terminal::Error(id) => {
            emitted[count] = id;
            count += 1;
            false
        }
        Terminal::LimitAfter(id) => {
            assert_eq!(emitted[count - 1], id);
            true
        }
    };

    // Independent oracle walks the original argv, with no split or positional merge.
    let mut expected = [u8::MAX; N + 1];
    let mut total = 0;
    if early {
        expected[total] = OPTION;
        total += 1;
    }
    for (i, bad) in failed.into_iter().enumerate() {
        if bad {
            expected[total] = i as u8;
            total += 1;
        }
    }
    if total == 0 {
        expected[0] = OPTION;
        total = 1;
    }
    assert_eq!(truncated, limit != 0 && total > limit);
    assert_eq!(count, if limit == 0 { total } else { total.min(limit) });
    for i in 0..count {
        assert_eq!(emitted[i], expected[i]);
    }
    kani::cover!(early && truncated && count == 1, "format error exhausts the budget ahead of an input");
    kani::cover!(
        !early && total == N && [a, b, c] == [0, 0, 1] && !truncated,
        "ordered symbol donors include a tie before the first file"
    );
    kani::cover!(!early && emitted[0] == OPTION, "all inputs succeed and reveal the mode conflict");
}
