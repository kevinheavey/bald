#![cfg(kani)]

// The executable survey covers conversion of the selected report to anyhow.
#[allow(dead_code)]
mod conflicts {
    include!("../src/conflicts.rs");
}

use bald_args_pe::PeArgs;
use bald_args_state::pe_sizes::{SizeErrors, SizeField};
use conflicts::{Conflict, Report};
use std::mem::ManuallyDrop;

// The decision returns the original numeric error or a literal diagnostic.
// Formatting and printing the selected lines happen after this boundary.
pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected formatting during diagnostic selection")
}

pub fn discard_error(_: &mut anyhow::Error) {}

#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard_error)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(12)]
fn coff_size_errors_respect_conflict_priority_and_the_selected_driver_limit() {
    let conflict: bool = kani::any();
    let mingw: bool = kani::any();
    let mut pe = ManuallyDrop::new(PeArgs::default());
    let mut sizes = ManuallyDrop::new(SizeErrors::default());
    let limit: usize = kani::any();
    let stack: bool = kani::any();
    let heap: bool = kani::any();
    if stack {
        sizes.set_llvm(&mut pe, SizeField::Stack, Err(anyhow::Error::msg("invalid number: S")));
    }
    if heap {
        sizes.set_llvm(&mut pe, SizeField::Heap, Err(anyhow::Error::msg("invalid number: H")));
    }
    let selected = if conflict { Conflict::Relocation } else { Conflict::Ordering };
    let report = ManuallyDrop::new(selected.report(&mut sizes, limit, mingw));
    let (paired, detail) = match &*report {
        Report::Single(error) => (false, error),
        Report::RelocationThen(error) => (true, error),
    };
    assert_eq!(paired, conflict && (stack || heap));
    let actual = *detail.downcast_ref::<&'static str>().expect("fixture and COFF diagnostics are literals");
    let expected = match (conflict, stack, heap, limit) {
        (true, false, false, _) => "/FIXED must not be specified with /DYNAMICBASE",
        (true, _, _, 1) if mingw => "too many errors emitted, stopping now (use --error-limit=0 to see all errors)",
        (true, _, _, 1) => "too many errors emitted, stopping now (use /errorlimit:0 to see all errors)",
        (true, true, _, _) => "invalid number: S",
        (true, false, true, _) => "invalid number: H",
        (false, true, _, _) => "invalid number: S",
        (false, false, true, _) => "invalid number: H",
        (false, false, false, _) => "/order and /call-graph-order-file may not be used together",
    };
    let index: usize = kani::any();
    assert_eq!(actual.len(), expected.len());
    assert_eq!(actual.as_bytes().get(index), expected.as_bytes().get(index));
    kani::cover!(conflict && stack && heap && limit == 0);
    kani::cover!(conflict && !stack && heap && limit == 1);
    kani::cover!(!conflict && stack && heap && limit == 1);
}
