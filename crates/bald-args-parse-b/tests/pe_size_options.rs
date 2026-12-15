#![cfg(kani)]

pub mod backtrace;

use anyhow::{Result, bail};
use bald_args_pe::{PeArgs, explicit};
use std::{mem::ManuallyDrop, path::PathBuf};

mod pe {
    include!("../src/pe.rs");
}

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("valid size operands formatted a diagnostic")
}

pub fn unexpected_error_drop(_: &mut anyhow::Error) {
    panic!("valid size operands discarded an error")
}

#[kani::proof]
#[kani::unwind(40)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn gnu_pe_size_operands_update_their_field_and_consume_only_their_value() {
    exercise(false);
}

#[kani::proof]
#[kani::unwind(40)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn mingw_size_operands_reset_an_omitted_commit_and_preserve_the_other_pair() {
    exercise(true);
}

fn exercise(lld: bool) {
    let fields: [u64; 4] = kani::any();
    let explicit_before: u8 = kani::any();
    let mut options = ManuallyDrop::new(PeArgs::default());
    [
        options.header.stack_reserve,
        options.header.stack_commit,
        options.header.heap_reserve,
        options.header.heap_commit,
    ] = fields;
    options.header.gnu_explicit = explicit_before;
    let heap: bool = kani::any();
    let joined: bool = kani::any();
    let pair: bool = kani::any();
    let mut errors = bald_args_state::pe_sizes::SizeErrors::default();
    let mut apply = |arg, following: &[&str]| {
        let mut argv = following.iter().copied();
        let result = ManuallyDrop::new(pe::handle((arg, arg), &mut argv, lld, None, &mut options, &mut errors));
        assert!(matches!(result.as_ref(), Ok(true)));
        assert_eq!(argv.next(), Some("--entry"));
        assert_eq!(argv.next(), None);
    };
    match (heap, joined, pair) {
        (false, false, false) => apply("--stack", &["0", "--entry"]),
        (false, false, true) => apply("--stack", &["2,0", "--entry"]),
        (true, false, false) => apply("--heap", &["0", "--entry"]),
        (true, false, true) => apply("--heap", &["2,0", "--entry"]),
        (false, true, true) => apply("--stack=2,0", &["--entry"]),
        (false, true, false) => apply("--stack=0", &["--entry"]),
        (true, true, true) => apply("--heap=2,0", &["--entry"]),
        (true, true, false) => apply("--heap=0", &["--entry"]),
    }
    assert!(ManuallyDrop::new(errors.finish()).is_ok());
    let mut expected = fields;
    let start = if heap { 2 } else { 0 };
    expected[start] = if pair { 2 } else { 0 };
    if pair {
        expected[start + 1] = 0;
    } else if lld {
        expected[start + 1] = 4096;
    }
    assert_eq!(
        [
            options.header.stack_reserve,
            options.header.stack_commit,
            options.header.heap_reserve,
            options.header.heap_commit
        ],
        expected
    );
    let reserve_bit = if heap { explicit::HEAP_RESERVE } else { explicit::STACK_RESERVE };
    assert_eq!(options.header.gnu_explicit, explicit_before | reserve_bit);
    kani::cover!(heap && joined && pair && fields[3] != 0);
    kani::cover!(!heap && !joined && !pair && fields[1] == 7);
}
