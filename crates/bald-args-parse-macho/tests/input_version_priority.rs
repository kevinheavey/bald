#![cfg(kani)]

pub mod backtrace;

use bald_args_common::InputKind;
use bald_args_parse_macho::dylib_versions::{DylibVersions, Target};
use bald_args_state::ParseState;
use bald_driver_options::Driver;
use bald_input_format::InputFormat;
use std::mem::ManuallyDrop;

// Model the file reader's answer. Other fixture names are sentinels: reading
// them would mean the parser did I/O on a successful or already fixed route.
fn input_evidence(_: &bald_par::Par, state: &ParseState<'_>) -> Option<InputFormat> {
    let [input] = state.input.inputs.as_slice() else { panic!("expected one positional input") };
    let InputKind::File(name) = &input.kind else { panic!("expected a file") };
    match name.as_ref() {
        "m" => Some(InputFormat::Macho),
        "e" => Some(InputFormat::Elf),
        "c" => Some(InputFormat::Coff),
        "w" => Some(InputFormat::Wasm),
        "?" => None,
        _ => panic!("unnecessary input probe"),
    }
}

pub fn numeric(value: &str) -> anyhow::Result<u32> {
    match value {
        "1" => Ok(0x10000),
        "bad" => Err(anyhow::Error::msg("malformed version")),
        _ => panic!("unknown fixture"),
    }
}

pub fn empty_format(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}
pub fn discard_error(_: &mut anyhow::Error) {}

type Detect = fn(&bald_par::Par, &ParseState<'_>) -> Option<InputFormat>;

// CBMC also considers unrelated two-argument callbacks for this indirect
// call. Prove which function the parser supplied before calling it directly.
pub fn checked_detector(detect: Detect, par: &bald_par::Par, state: &ParseState<'_>) -> Option<InputFormat> {
    assert!(std::ptr::fn_addr_eq(detect, input_evidence as Detect));
    input_evidence(par, state)
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::stub(bald_args_parse_macho::dylib_versions::call_detector, checked_detector)]
#[kani::stub(bald_args_values::parse_dylib_version, numeric)]
#[kani::stub(std::fmt::format, empty_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard_error)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(32)]
fn version_failures_preserve_the_recognized_format_for_diagnostic_dispatch() {
    bald_par::Par::enter(check_version_dispatch);
}

fn check_version_dispatch(par: &bald_par::Par) {
    let mut state = ManuallyDrop::new(ParseState::default());
    let (linking, bad, native): (bool, bool, bool) = kani::any();
    let initial = match kani::any::<u8>() {
        0 => Some(InputFormat::Macho),
        1 => Some(InputFormat::Elf),
        2 => Some(InputFormat::Coff),
        3 => Some(InputFormat::Wasm),
        _ => None,
    };
    let index: usize = kani::any();
    kani::assume(index < 5);
    let evidence =
        [Some(InputFormat::Macho), Some(InputFormat::Elf), Some(InputFormat::Coff), Some(InputFormat::Wasm), None]
            [index];
    let probes = bad && linking && native && initial.is_none();
    state.input.push_file(if probes { ["m", "e", "c", "w", "?"][index] } else { "!" });

    let mut versions = DylibVersions::default();
    assert!(versions.take_option("-current_version", &mut [if bad { "bad" } else { "1" }].into_iter()));
    let mut frontend = initial;
    let target = if linking {
        Target::for_link(&mut frontend, input_evidence, par).for_driver(if native {
            Driver::Native
        } else {
            Driver::Elf
        })
    } else {
        Target::Options
    };
    let result = ManuallyDrop::new(versions.finish_parse(&mut state, target));
    let expected = if probes { evidence } else { initial };
    assert_eq!(frontend, expected);
    assert_eq!(result.is_ok(), !bad);
    if let Err(error) = result.as_ref() {
        let message = error.downcast_ref::<&'static str>().copied();
        assert_eq!(message == Some("must specify -platform_version"), linking && expected == Some(InputFormat::Macho));
    } else {
        assert_eq!(state.macho.current_version, Some(0x10000));
    }
    kani::cover!(probes && frontend == Some(InputFormat::Macho));
    kani::cover!(probes && frontend == Some(InputFormat::Wasm));
    kani::cover!(bad && linking && !native && initial.is_none() && evidence == Some(InputFormat::Macho));
}
