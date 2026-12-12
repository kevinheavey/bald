#![cfg(kani)]

use anyhow::{Result, bail};
use bald_args_common::{Input, InputKind};
use bald_args_macho::MachoArgs;
use bald_args_output_mode::OutputMode;
use bald_args_spelling::JoinedValues;
use bald_args_state::{CommonState, InputState, ParseAction, ParseState, PrintRequest};
use bald_args_values::check_input_format;
use std::{mem::ManuallyDrop, path::PathBuf};

mod driver {
    include!("../src/driver.rs");
}

#[derive(Clone, Copy)]
enum Request {
    Help,
    Version,
    ShortVersion,
    CapitalVersion,
}

pub mod valid_driver {
    include!("support/valid_driver.rs");
}

#[kani::proof]
#[kani::stub(anyhow::Error::msg, valid_driver::unexpected_error)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, valid_driver::unexpected_error_drop)]
#[kani::stub(bald_args_macho::for_filelist, valid_driver::unexpected_filelist)]
#[kani::stub(std::fmt::format, valid_driver::unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(16)]
fn elf_information_precedence_respects_option_ownership_in_every_output_mode() {
    let mut s = ManuallyDrop::new(ParseState::default());
    s.common.mode = OutputMode::arbitrary_elf(true);
    let event = kani::any::<u8>() % 8;
    let (conflict, prior_help) = match event {
        0 => check::<0, false>(&mut s),
        1 => check::<1, false>(&mut s),
        2 => check::<2, false>(&mut s),
        3 => check::<3, false>(&mut s),
        4 => check::<0, true>(&mut s),
        5 => check::<1, true>(&mut s),
        6 => check::<2, true>(&mut s),
        _ => check::<3, true>(&mut s),
    };
    kani::cover!(event == 1 && conflict && prior_help, "help survives a later version in conflicting modes");
    kani::cover!(event == 4 && !prior_help, "an entry named --help is data");
}

// Specialize the word and role so symbolic execution follows only that handler.
fn check<const OPTION: u8, const OPERAND: bool>(s: &mut ParseState) -> (bool, bool) {
    let (request, word) = match OPTION {
        0 => (Request::Help, "--help"),
        1 => (Request::Version, "--version"),
        2 => (Request::ShortVersion, "-v"),
        _ => (Request::CapitalVersion, "-V"),
    };
    let prior_help: bool = kani::any();
    let prior_version: bool = kani::any();
    let prior_banner: bool = kani::any();
    s.common.deferred_print = if prior_help {
        Some(PrintRequest::Help)
    } else if prior_version {
        Some(PrintRequest::Version)
    } else {
        None
    };
    s.common.print_version = prior_banner;
    let before = (s.common.mode.shared(), s.common.mode.pie(), s.common.mode.relocatable());
    let mut rest = [word, "next.o"].into_iter();
    let mut argv = JoinedValues::new(&mut rest, true);
    let result = ManuallyDrop::new(driver::handle(
        if OPERAND { "-e" } else { word },
        &mut argv,
        driver::State {
            input: &mut s.input,
            formats: &mut s.script.input_format_events,
            common: &mut s.common,
            macho: &mut s.macho,
            elf_link: &mut s.elf_link,
            elf_dynamic: &mut s.elf_dynamic,
        },
    ));
    assert!(matches!(&*result, Ok(ParseAction::Handled)));
    assert_eq!(argv.next(), Some(if OPERAND { "next.o" } else { word }));
    let help = prior_help || !OPERAND && matches!(request, Request::Help);
    let version = !help && (prior_version || !OPERAND && matches!(request, Request::Version));
    assert_eq!(matches!(s.common.deferred_print, Some(PrintRequest::Help)), help);
    assert_eq!(matches!(s.common.deferred_print, Some(PrintRequest::Version)), version);
    assert_eq!(s.common.deferred_print.is_none(), !help && !version);
    assert_eq!(
        s.common.print_version,
        prior_banner || !OPERAND && matches!(request, Request::ShortVersion | Request::CapitalVersion)
    );
    if OPERAND {
        let name = s.common.args.entry.as_bytes();
        assert!(s.common.args.entry.explicit());
        assert_eq!(name.len(), word.len());
        let index = usize::from(kani::any::<u8>());
        if index < name.len() {
            assert_eq!(name[index], word.as_bytes()[index]);
        }
    }
    assert_eq!((s.common.mode.shared(), s.common.mode.pie(), s.common.mode.relocatable()), before);
    (before.0 && before.1, prior_help)
}
