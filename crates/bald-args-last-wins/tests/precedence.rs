#![cfg(kani)]

use bald_args_last_wins::{Deferred, Grammar};

// Diagnostic text and error destruction are outside this selection rule.
pub fn discard_error(_: &mut anyhow::Error) {}

fn expect_error(errors: &mut Deferred, expected: u8) {
    let error = errors.finish().expect_err("missing deferred operand");
    assert_eq!(error.downcast_ref::<u8>(), Some(&expected));
}

#[kani::proof]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard_error)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(14)]
fn forwarded_assignment_only_replaces_a_translated_base_when_claimed_and_matching() {
    // A separate MinGW image base followed by a COFF assignment.
    let first = "--image-base";
    let same = "/BASE:2";
    let other = "/align:2";
    // The handler supplies its verdict. Conversion of the operand is
    // checked separately by the public parser and real-link comparisons.
    let matching: bool = kani::any();
    let claimed: bool = kani::any();
    let failed = claimed && kani::any();
    let mut errors = Deferred::default();
    let occurrence = errors.begin(first, Some(Grammar::MingwLld));
    occurrence.reject(&mut errors, anyhow::Error::msg(1u8)).unwrap();
    let result = if failed { Err(anyhow::Error::msg(2u8)) } else { Ok(claimed) };
    let taken = if matching { errors.coff(same, result) } else { errors.coff(other, result) };
    assert_eq!(taken.unwrap(), claimed);
    if !matching || !claimed {
        expect_error(&mut errors, 1);
    }
    if failed {
        expect_error(&mut errors, 2);
    }
    assert!(errors.finish().is_ok());
    kani::cover!(matching && claimed && !failed);
    kani::cover!(!matching && failed);
    kani::cover!(matching && !claimed);
}
