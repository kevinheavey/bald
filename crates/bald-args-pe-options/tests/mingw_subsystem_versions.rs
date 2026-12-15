#![cfg(kani)]

pub mod support;

use bald_args_diagnostics::Diagnostics;
use bald_args_pe::{PeArgs, Subsystem};
use bald_args_pe_defaults::gnu::finish;
use bald_args_pe_values::mingw::{set_subsystem, set_version};
use bald_args_state::ParseState;
use std::mem::ManuallyDrop;

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("valid version operands formatted an error")
}

pub fn unexpected_warning(_: &Diagnostics, _: std::fmt::Arguments<'_>) {
    panic!("valid version operands issued a warning")
}

// Only the name lookup is replaced. The production parser still has to
// split the colon and distinguish a missing minor from an explicit zero.
pub fn console(value: &str) -> anyhow::Result<bald_args_pe_values::Subsystem> {
    assert_eq!(value.as_bytes(), b"console");
    Ok((Some(Subsystem(3)), None))
}

pub fn unexpected_output_default(_: &mut ParseState<'_>) {
    panic!("the output path was explicit")
}

fn component(pe: &mut PeArgs, selector: u8) {
    let result = match selector {
        0 => return,
        1 => set_version(pe, "--major-os-version", "12", true),
        2 => set_version(pe, "--major-subsystem-version", "12", true),
        _ => set_version(pe, "--minor-subsystem-version", "12", true),
    };
    assert!(ManuallyDrop::new(result).is_ok());
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, support::unexpected_trace)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(Diagnostics::warn, unexpected_warning)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_args_pe_values::subsystem, console)]
#[kani::stub(bald_args_pe_defaults::apply, unexpected_output_default)]
#[kani::unwind(32)]
fn mingw_version_components_survive_a_later_subsystem_name() {
    let mut state = ManuallyDrop::new(ParseState::default());
    state.set_lld(true, Vec::new());
    state.common.args.output_explicit = true;
    let diagnostics = ManuallyDrop::new(Diagnostics::default());
    // A preceding --subsystem windows:M.m can set either 16-bit component.
    let prior: (u16, u16) = kani::any();
    state.pe.header.subsystem_version = prior;
    state.pe.header.mingw_subsystem_version = prior;

    // With an OS or subsystem component anywhere in argv, LLVM builds one
    // /subsystem using the last assignment to each component. Otherwise it
    // uses only the version attached to the winning subsystem name.
    let selector = kani::any::<u8>() % 4;
    let after: bool = kani::any();
    if !after {
        component(&mut state.pe, selector);
    }
    let name = kani::any::<u8>() % 3;
    let result = match name {
        0 => set_subsystem(&diagnostics, &mut state.pe, "console", true),
        1 => set_subsystem(&diagnostics, &mut state.pe, "console:8", true),
        _ => set_subsystem(&diagnostics, &mut state.pe, "console:8.3", true),
    };
    assert!(ManuallyDrop::new(result).is_ok());
    if after {
        component(&mut state.pe, selector);
    }
    finish(&mut state);

    let major = if selector == 2 && (after || name == 0) {
        12
    } else if name != 0 {
        8
    } else {
        prior.0
    };
    let minor = if selector == 3 && (after || name != 2) {
        12
    } else if name == 2 {
        3
    } else {
        prior.1
    };
    let expected = if selector != 0 { (major, minor) } else { [(6, 0), (8, 0), (8, 3)][name as usize] };
    assert_eq!(state.pe.header.subsystem_version, expected);
    assert_eq!(state.pe.subsystem.map(|subsystem| subsystem.0), Some(3));
    assert_eq!(state.pe.header.os_version, if selector == 1 { (12, 0) } else { (6, 0) });
    kani::cover!(selector == 1 && after && name == 0 && prior == (7, 9));
    kani::cover!(selector == 2 && after && name == 1 && prior == (7, 9));
}
