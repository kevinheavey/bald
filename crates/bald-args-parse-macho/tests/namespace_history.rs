#![cfg(kani)]

pub mod backtrace;

use bald_args_macho::{MachoArgs, UndefinedTreatment};
use bald_args_parse_macho::{State, handle};
use bald_args_state::{CommonState, ElfLinkState};
use std::mem::ManuallyDrop;

fn treatment(index: u8) -> UndefinedTreatment {
    match index {
        0 => UndefinedTreatment::Error,
        1 => UndefinedTreatment::DynamicLookup,
        2 => UndefinedTreatment::Suppress,
        _ => UndefinedTreatment::Warning,
    }
}

// Valid namespace and treatment switches never construct a formatted diagnostic.
#[allow(dead_code, reason = "called through a Kani stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected formatting")
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(24)]
fn a_namespace_or_treatment_switch_preserves_the_other_request() {
    let mut common = ManuallyDrop::new(CommonState::default());
    let mut elf = ManuallyDrop::new(ElfLinkState::default());
    let mut macho = ManuallyDrop::new(MachoArgs::default());
    assert!(!macho.flat_namespace && macho.undefined == UndefinedTreatment::Error);
    let old_flat: bool = kani::any();
    let old_treatment = treatment(kani::any::<u8>() & 3);
    macho.flat_namespace = old_flat;
    macho.undefined = old_treatment;
    let state = State { common: &mut common, elf_link: &mut elf, macho: &mut macho };
    let change_namespace: bool = kani::any();
    if change_namespace {
        let flat: bool = kani::any();
        let mut words = ["-undefined"].into_iter();
        let result = if flat {
            handle("-flat_namespace", &mut words, state)
        } else {
            handle("-twolevel_namespace", &mut words, state)
        };
        assert!(matches!(result, Ok(true)));
        assert_eq!(words.len(), 1);
        assert_eq!(macho.flat_namespace, flat);
        assert!(macho.undefined == old_treatment);
    } else {
        let index = kani::any::<u8>() & 3;
        let mut words =
            [["error", "dynamic_lookup", "suppress", "warning"][usize::from(index)], "-flat_namespace"].into_iter();
        // Both raw ld64 spelling and the parser's normalized spelling reach this handler.
        let result = if kani::any() {
            handle("-undefined", &mut words, state)
        } else {
            handle("--undefined-treatment", &mut words, state)
        };
        assert!(matches!(result, Ok(true)));
        assert_eq!(words.len(), 1);
        assert_eq!(macho.flat_namespace, old_flat);
        assert!(macho.undefined == treatment(index));
    }
    assert!(macho.warnings.is_empty());
    kani::cover!(change_namespace && macho.flat_namespace != old_flat);
    kani::cover!(!change_namespace && macho.undefined != old_treatment);
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(24)]
fn explicit_icf_disable_overrides_every_prior_request() {
    use bald_args_common::IcfArg;
    use bald_args_state::IcfRequest;

    let mut common = ManuallyDrop::new(CommonState::default());
    let mut elf = ManuallyDrop::new(ElfLinkState::default());
    let mut macho = ManuallyDrop::new(MachoArgs::default());
    let previous = match kani::any::<u8>() & 3 {
        0 => IcfRequest::SafeThunks,
        1 => IcfRequest::Mode(IcfArg::All),
        2 => IcfRequest::Mode(IcfArg::Safe),
        _ => IcfRequest::Mode(IcfArg::None),
    };
    common.icf = previous;
    macho.deduplicate = kani::any();
    let optimization: u8 = kani::any();
    macho.optimize = optimization;
    macho.ld64_syntax = kani::any();
    let alias: bool = kani::any();
    let mut words = ["object.o"].into_iter();
    let state = State { common: &mut common, elf_link: &mut elf, macho: &mut macho };
    let result =
        if alias { handle("-no_deduplicate", &mut words, state) } else { handle("--icf=none", &mut words, state) };
    assert!(matches!(result, Ok(true)));
    assert_eq!(words.len(), 1);
    assert!(common.icf == IcfRequest::Mode(IcfArg::None));
    assert_eq!(macho.deduplicate, Some(false));
    assert_eq!(macho.optimize, optimization);
    assert!(macho.warnings.is_empty());
    kani::cover!(alias && previous == IcfRequest::SafeThunks);
    kani::cover!(!alias && optimization > 0 && previous == IcfRequest::Mode(IcfArg::All));
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(32)]
fn dylib_safety_and_retention_switches_preserve_independent_requests() {
    let mut common = ManuallyDrop::new(CommonState::default());
    let mut elf = ManuallyDrop::new(ElfLinkState::default());
    let mut macho = ManuallyDrop::new(MachoArgs::default());
    assert!(!macho.app_extension_safe && !macho.dead_strippable_dylib && !macho.dead_strip_dylibs);
    let safe: bool = kani::any();
    let marked: bool = kani::any();
    let strip: bool = kani::any();
    macho.app_extension_safe = safe;
    macho.dead_strippable_dylib = marked;
    macho.dead_strip_dylibs = strip;
    let state = State { common: &mut common, elf_link: &mut elf, macho: &mut macho };
    let mut args = ["libnext.dylib"].into_iter();
    let switch = kani::any::<u8>() & 3;
    let result = match switch {
        0 => handle("-application_extension", &mut args, state),
        1 => handle("-no_application_extension", &mut args, state),
        2 => handle("-mark_dead_strippable_dylib", &mut args, state),
        _ => handle("-dead_strip_dylibs", &mut args, state),
    };
    assert!(matches!(result, Ok(true)));
    assert_eq!(args.next(), Some("libnext.dylib"));
    assert_eq!(macho.app_extension_safe, switch == 0 || (switch > 1 && safe));
    assert_eq!(macho.dead_strippable_dylib, marked || switch == 2);
    assert_eq!(macho.dead_strip_dylibs, strip || switch == 3);
}
