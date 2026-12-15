#![cfg(kani)]

use anyhow::{Result, bail};
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::SectionOrder;
use bald_args_script::read_symbol_list;
use bald_args_state::{CommonState, DiagnosticsState, ElfLayoutState, InputState};
use bald_args_values::{parse_compress_rule, parse_u64};
use std::{
    mem::ManuallyDrop,
    path::{Path, PathBuf},
};

mod reporting {
    include!("../src/reporting.rs");
}

// These parser proofs must fail if they try to display a backtrace.
// Keep the symbol resolver out of the verifier input.
pub fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected backtrace formatting")
}

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("a valid side-output request formatted an error")
}

pub fn unexpected_drop(_: &mut anyhow::Error) {
    panic!("a valid side-output request discarded an error")
}

pub fn unexpected_ordering(
    _: &mut Vec<PathBuf>,
    _: Option<&Path>,
    _: &str,
    _: &mut u64,
    _: bool,
) -> Result<bald_args_script::SectionOrderingFile> {
    panic!("a trace operand opened a section ordering file")
}

pub fn unexpected_symbols(
    _: &mut Vec<PathBuf>,
    _: Option<&Path>,
    _: &str,
    _: &mut u64,
    _: bool,
) -> Result<Vec<Vec<u8>>> {
    panic!("a trace operand opened a symbol list")
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::stub(bald_args_script::read_section_ordering, unexpected_ordering)]
#[kani::stub(bald_args_script::read_symbol_list, unexpected_symbols)]
#[kani::unwind(19)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_drop)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn the_trace_file_operand_owns_an_option_looking_word_and_preserves_the_debug_request() {
    let mut diagnostics = ManuallyDrop::new(DiagnosticsState::default());
    let mut common = ManuallyDrop::new(CommonState::default());
    let debug: bool = kani::any();
    if debug {
        diagnostics.separate_debug_file.set_name("debug");
    }
    common.time_trace.set_name("earlier");
    let empty: bool = kani::any();
    let mut words = [if empty { "" } else { "-o" }, "next.o"].into_iter();
    let result = ManuallyDrop::new(reporting::handle(
        &Diagnostics::default(),
        "--time-trace-file",
        &mut words,
        reporting::State {
            input: &mut ManuallyDrop::new(InputState::default()),
            diagnostics: &mut diagnostics,
            elf_layout: &mut ManuallyDrop::new(ElfLayoutState::default()),
            common: &mut common,
        },
    ));
    assert!(matches!(*result, Ok(true)));
    assert_eq!(words.next(), Some("next.o"));
    assert!(words.next().is_none());
    let image = std::path::Path::new("image");
    let trace = common.time_trace.trace_path(image).unwrap();
    let bytes = trace.as_os_str().as_encoded_bytes();
    let expected = if empty { &b"image.time-trace.json"[..] } else { &b"-o"[..] };
    assert_eq!(bytes.len(), expected.len());
    let index = usize::from(kani::any::<u8>());
    if index < bytes.len() {
        assert_eq!(bytes[index], expected[index]);
    }
    let path = std::mem::take(&mut diagnostics.separate_debug_file).into_debug(image, |_| {});
    assert_eq!(path.as_deref().map(|p| p.as_os_str().as_encoded_bytes()), debug.then_some(&b"debug"[..]));
    kani::cover!(debug && !empty);
}
