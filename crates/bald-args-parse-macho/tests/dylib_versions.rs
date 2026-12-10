#![cfg(kani)]

use bald_args_macho::MachoArgs;
use bald_args_parse_macho::{State, dylib_versions::DylibVersions, handle};
use bald_args_state::{CommonState, ElfLinkState};
use std::mem::ManuallyDrop;

// The result and version fields are observed independently of diagnostic text.
pub fn diagnostic_text(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}

pub fn discard_error(_: &mut anyhow::Error) {}

// Summarize only the status and packed value for the operands in these histories.
// A separate harness checks the summary against the real numeric parser.
pub fn numeric_fixture(value: &str) -> anyhow::Result<u32> {
    match value {
        "1" => Ok(0x10000),
        "1.2.3" => Ok(0x10203),
        "4.5" => Ok(0x40500),
        "" | "bad" => Err(anyhow::Error::msg("malformed version")),
        _ => panic!("unexpected dylib-version operand"),
    }
}

#[kani::proof]
#[kani::stub(std::fmt::format, diagnostic_text)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(8)]
fn numeric_summary_agrees_for_every_dylib_version_fixture() {
    fn check(value: &'static str) {
        let parsed = ManuallyDrop::new(bald_args_values::parse_dylib_version(value));
        let expected = ManuallyDrop::new(numeric_fixture(value));
        assert_eq!(parsed.as_ref().ok(), expected.as_ref().ok());
    }
    check("1");
    check("1.2.3");
    check("4.5");
    check("");
    check("bad");
}

fn argument(compatibility: bool, alias: bool) -> &'static str {
    match (compatibility, alias) {
        (true, true) => "-dylib_compatibility_version",
        (true, false) => "-compatibility_version",
        (false, true) => "-dylib_current_version",
        (false, false) => "-current_version",
    }
}

#[kani::proof]
#[kani::stub(bald_args_values::parse_dylib_version, numeric_fixture)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard_error)]
#[kani::stub(std::fmt::format, diagnostic_text)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(32)]
fn dylib_version_aliases_replace_only_their_own_field_before_validation() {
    let mut macho = ManuallyDrop::new(MachoArgs::default());
    macho.ld64_syntax = true;
    let mut versions = DylibVersions::default();
    let first: bool = kani::any();
    let second: bool = kani::any();
    let bad: bool = kani::any();
    let old = if bad { "bad" } else { "1.2.3" };
    for (compatibility, value) in [(first, old), (second, "4.5")] {
        let mut words = [value, "next.o"].into_iter();
        assert!(versions.take_option(argument(compatibility, kani::any()), &mut words));
        assert_eq!(words.next(), Some("next.o"));
    }

    let result = ManuallyDrop::new(versions.finish(&mut macho, true));
    assert_eq!(result.is_ok(), !bad || first == second);
    if result.is_ok() {
        let prior = (first != second).then_some(0x10203);
        let new = Some(0x40500);
        assert_eq!(macho.current_version, if second { prior } else { new });
        assert_eq!(macho.compatibility_version, if second { new } else { prior });
    }
    kani::cover!(bad && first == second && result.is_ok());
    kani::cover!(bad && first != second && result.is_err());
}

#[kani::proof]
#[kani::stub(std::fmt::format, diagnostic_text)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(20)]
fn macho_help_is_scheduled_only_when_it_is_a_separate_option() {
    use bald_args_state::PrintRequest;

    let mut common = ManuallyDrop::new(CommonState::default());
    let mut elf = ManuallyDrop::new(ElfLinkState::default());
    let mut macho = ManuallyDrop::new(MachoArgs::default());
    macho.ld64_syntax = true;
    let mut versions = DylibVersions::default();
    let separate: bool = kani::any();
    let mut words =
        if separate { ["bad", "-help", "next.o"].as_slice() } else { ["-help", "next.o"].as_slice() }.iter().copied();
    assert!(versions.take_option("-current_version", &mut words));
    assert!(common.deferred_print.is_none());
    if separate {
        assert_eq!(words.next(), Some("-help"));
        assert!(!versions.take_option("-help", &mut words));
        let state = State { common: &mut common, elf_link: &mut elf, macho: &mut macho };
        assert!(matches!(handle("-help", &mut words, state), Ok(true)));
    }
    assert_eq!(matches!(common.deferred_print, Some(PrintRequest::Help)), separate);
    assert_eq!(words.next(), Some("next.o"));
    assert!(words.next().is_none());
}

#[kani::proof]
#[kani::stub(bald_args_values::parse_dylib_version, numeric_fixture)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard_error)]
#[kani::stub(std::fmt::format, diagnostic_text)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(32)]
fn only_a_missing_operand_discards_the_previous_version_requests() {
    let mut versions = DylibVersions::default();
    let mut macho = ManuallyDrop::new(MachoArgs::default());
    assert!(versions.take_option("-current_version", &mut ["1"].into_iter()));
    let name = argument(kani::any(), kani::any());
    let empty: bool = kani::any();
    let mut word = empty.then_some("").into_iter();
    assert!(versions.take_option(name, &mut word));
    assert_eq!(versions.missing_operand(), if empty { None } else { Some(name) });
    let result = ManuallyDrop::new(versions.finish(&mut macho, true));
    assert!(result.is_err());
}
