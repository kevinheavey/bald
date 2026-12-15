#![cfg(kani)]

use bald_args_elf::OutputKind;
use bald_args_native::elf_output::{finish_options, resolve};
use bald_args_state::ParseState;
use std::mem::ManuallyDrop;

pub fn unexpected_drop(_: &mut anyhow::Error) {
    panic!("the captured diagnostic must remain live")
}

#[kani::proof]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_drop)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(10)]
fn early_output_validation_preserves_four_error_lines() {
    check::<true>();
}

#[kani::proof]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_drop)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(10)]
fn final_kind_resolution_preserves_three_error_lines() {
    check::<false>();
}

fn check<const INDEX: bool>() {
    let mut state = ManuallyDrop::new(ParseState::default());
    state.set_lld(true, Vec::new());
    for kind in [OutputKind::Pie, OutputKind::Relocatable] {
        assert!(state.common.mode.select(kind, false).is_ok());
    }
    state.input.push_file("x");
    state.elf_dynamic.args.filter.push(String::new());
    state.elf_dynamic.args.auxiliary.push(String::new());
    state.diagnostics.args.gdb_index = INDEX;
    state.diagnostics.args.error_limit = 0;
    let first = finish_options(&mut state, false, true);
    assert_eq!(first.is_err(), INDEX);
    let error = ManuallyDrop::new(match first {
        Err(error) => error,
        Ok(()) => resolve(&state, false).expect_err("partial PIE must be rejected"),
    });
    let text = error
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| error.downcast_ref::<&'static str>().copied())
        .expect("expected a text diagnostic");
    let expected = if INDEX {
        "-F may not be used without -shared\n-f may not be used without -shared\n-r and --gdb-index may not be used together\n-r and -pie may not be used together"
    } else {
        "-F may not be used without -shared\n-f may not be used without -shared\n-r and -pie may not be used together"
    };
    let byte: usize = kani::any();
    assert_eq!(text.len(), expected.len());
    assert_eq!(text.as_bytes().get(byte), expected.as_bytes().get(byte));
    if INDEX {
        kani::cover!(byte == expected.len() - 1, "early rejection preserves four complete lines");
    } else {
        kani::cover!(byte == expected.len() - 1, "final kind resolution preserves three complete lines");
    }
}

// Fail if the proof reaches backtrace formatting, keeping the
// standard library's symbol resolver out of the verifier input.
pub fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected backtrace formatting")
}
