#![cfg(kani)]

use bald_args_pe_options::slash::{Flags, finish};
use bald_args_state::ParseState;
use bald_call_graph_types::NamedCallGraphEdge;
use std::mem::ManuallyDrop;

// These two conflicts use literal diagnostics. No sysroot or toolchain
// directory was supplied, so enumerating a directory would be a failure.
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected formatted diagnostic")
}

#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_directory<P>(path: P) -> std::io::Result<std::fs::ReadDir> {
    std::mem::forget(path);
    panic!("unexpected directory lookup")
}

// All side outputs and implicit output naming are disabled in this fixture.
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_extension<S>(_: &std::path::Path, extension: S) -> std::path::PathBuf {
    std::mem::forget(extension);
    panic!("unexpected derived output path")
}

#[kani::proof]
#[kani::stub(std::path::Path::with_extension, unexpected_extension)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::fs::read_dir, unexpected_directory)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(6)]
fn relocation_conflict_precedes_incompatible_ordering_requests() {
    let mut state = ManuallyDrop::new(ParseState::default());
    state.common.output_explicit = true;
    state.pe.lld_link = true;
    let fixed: bool = kani::any();
    let dynamic: Option<bool> = kani::any();
    state.pe.fixed = fixed;
    state.pe.dynamic_base = dynamic;
    state.pe.order = vec!["hot".into()];
    state.optimization.call_graph_order = vec![NamedCallGraphEdge::new("a", "b", 1)];
    let result = ManuallyDrop::new(finish(&mut state, Flags::default()));
    let relocation_conflict = fixed && dynamic == Some(true);
    let expected = if relocation_conflict {
        "/FIXED must not be specified with /DYNAMICBASE"
    } else {
        "/order and /call-graph-order-file may not be used together"
    };
    assert!(state.pe.lld_link);
    assert_eq!(state.pe.fixed, fixed);
    assert_eq!(state.pe.dynamic_base, dynamic);
    let error = result.as_ref().expect_err("incompatible ordering rules must reject the link");
    let actual = error.downcast_ref::<&'static str>().expect("expected a literal COFF conflict");
    let at: usize = kani::any();
    assert_eq!(actual.len(), expected.len());
    assert_eq!(actual.as_bytes().get(at), expected.as_bytes().get(at));
    kani::cover!(relocation_conflict);
    kani::cover!(fixed && dynamic.is_none());
}
