#![cfg(kani)]

pub mod support;
use bald_args_diagnostics::Diagnostics;
#[allow(dead_code)]
mod pe {
    include!("../src/pe.rs");
}
use bald_args_state::ParseState;
use std::mem::ManuallyDrop;

// The status of each handler is observed. The formatted text and a captured
// backtrace do not affect whether the parser accepts the superseded operand.
pub fn diagnostic_text(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, support::unexpected_trace)]
#[kani::stub(std::fmt::format, diagnostic_text)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_drop)]
#[kani::unwind(12)]
fn lld_link_accepts_an_empty_entry_before_a_final_named_entry() {
    let mut state = ManuallyDrop::new(ParseState::default());
    let diagnostics = Diagnostics::default();
    let empty = kani::any();
    let prior = ManuallyDrop::new(if empty {
        pe::handle("/entry:", &mut state, &diagnostics, pe::Syntax::LldLink)
    } else {
        pe::handle("/entry:x", &mut state, &diagnostics, pe::Syntax::LldLink)
    });
    assert!(matches!(*prior, Ok(true)), "a superseded entry operand is accepted");
    let last = ManuallyDrop::new(pe::handle("/entry:y", &mut state, &diagnostics, pe::Syntax::LldLink));
    assert!(matches!(*last, Ok(true)));
    assert!(state.common.args.entry.explicit());
    assert_eq!(state.common.args.entry.as_bytes(), b"y");
    assert!(state.pe_entry.resolve(false).validate_name().is_ok());
    kani::cover!(empty, "a named entry replaces an empty one");
}

pub fn unexpected_drop(_: &mut anyhow::Error) {
    panic!("a valid option discarded an error")
}
