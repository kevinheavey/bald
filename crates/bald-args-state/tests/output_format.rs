#![cfg(kani)]

use bald_args_elf_formats::RawFormat;
use bald_args_state::ParseState;
use bald_script_types::{OutputFormat, OutputFormatEvent};
use std::mem::ManuallyDrop;

fn directive(binary: bool, position: usize) -> OutputFormatEvent {
    let name = if binary { "binary" } else { "elf" };
    OutputFormatEvent { before_input: position, format: OutputFormat { names: vec![name.into()] } }
}

// Model UTF-8 validation only for the two known ASCII directive names.
#[allow(dead_code, reason = "called by a Kani stub")]
fn fixture_utf8(bytes: &[u8]) -> Result<&str, std::str::Utf8Error> {
    if bytes == b"binary" {
        Ok("binary")
    } else {
        assert!(bytes == b"elf");
        Ok("elf")
    }
}

#[kani::proof]
#[kani::stub(std::str::from_utf8, fixture_utf8)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(9)]
fn first_script_format_and_final_cli_format_select_the_elf_writer() {
    let mut state = ManuallyDrop::new(ParseState::default());
    let (lld, first, second): (bool, bool, bool) = kani::any();
    let cli = kani::any::<u8>() % 3; // no override, native ELF, binary
    state.set_lld(lld, Vec::new());
    state.optimization.args.oformat_explicit = cli != 0;
    state.optimization.args.oformat = (cli == 2).then_some(RawFormat::Binary);
    state.script.format_events = vec![directive(first, 0), directive(second, 1)];
    assert!(ManuallyDrop::new(state.finish_output_format()).is_ok());
    let expected = match cli {
        0 => first,
        1 => lld && first,
        _ => true,
    };
    assert!(state.optimization.args.oformat == expected.then_some(RawFormat::Binary));
    assert_eq!(state.script.script_targets.len(), usize::from(!first));
    if !first {
        assert!(state.script.script_targets[0].as_bytes() == b"elf");
    }
    kani::cover!(lld && first && !second && cli == 1, "script binary survives an explicit ELF format in LLD");
    kani::cover!(!lld && first && !second && cli == 1, "an explicit ELF format overrides script binary in GNU");
    kani::cover!(!first && second && cli == 0, "a later binary directive cannot replace an earlier ELF directive");
}
