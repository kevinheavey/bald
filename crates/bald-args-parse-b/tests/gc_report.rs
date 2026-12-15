#![cfg(kani)]

pub mod backtrace;

use anyhow::Result;
use bald_args_common::GcReport;
use bald_args_diagnostics::Diagnostics;
use bald_args_macho::MachoArgs;
use bald_args_package_metadata::parse_package_metadata;
use bald_args_pe::PeArgs;
use bald_args_script::read_symbol_list;
use bald_args_state::{
    CommonState, DiagnosticsState, ElfDynamicState, ElfLayoutState, ElfLinkState, InputScope, OptimizationState,
    ParseAction, ParseState,
};
use bald_args_values::push_defsym;
use std::mem::ManuallyDrop;
use std::path::PathBuf;

mod core {
    include!("../src/core.rs");
}

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("a report flag formatted a diagnostic")
}

pub fn unexpected_drop(_: &mut anyhow::Error) {
    panic!("a report flag discarded an error")
}

#[kani::proof]
#[kani::unwind(24)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_drop)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn disabling_a_gc_report_releases_every_prior_destination_without_consuming_an_input() {
    let mut state = ManuallyDrop::new(ParseState::default());
    let state = &mut *state;
    let prior: u8 = kani::any();
    state.elf_link.args.gc_report = match prior & 3 {
        0 => GcReport::Disabled,
        1 => GcReport::DefaultStream,
        2 => GcReport::File("/dev/stdout".into()),
        _ => GcReport::File("report".into()),
    };
    let collect = kani::any();
    state.elf_layout.args.gc_sections = collect;
    let mut argv = ["input.o"].into_iter();
    let result = ManuallyDrop::new(core::handle(
        &Diagnostics::default(),
        "--no-print-gc-sections",
        &mut argv,
        core::State {
            input: InputScope::new(&mut state.input, &mut state.input_stack),
            input_group: 0,
            input_position: 0,
            common: &mut state.common,
            diagnostics: &mut state.diagnostics,
            elf_dynamic: &mut state.elf_dynamic,
            elf_layout: &mut state.elf_layout,
            elf_link: &mut state.elf_link,
            macho: &mut state.macho,
            optimization: &mut state.optimization,
            pe: &mut state.pe,
        },
    ));
    assert!(matches!(*result, Ok(ParseAction::Handled)));
    assert!(!state.elf_link.args.gc_report.enabled());
    assert!(!state.elf_link.args.gc_report.uses_default_stream());
    assert!(state.elf_link.args.gc_report.path().is_none());
    assert_eq!(state.elf_layout.args.gc_sections, collect);
    assert_eq!(argv.next(), Some("input.o"));
    kani::cover!(collect && prior & 3 == 2);
}
